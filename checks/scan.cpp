// Strict totient LIS, all cutoffs in one pass. C++17, GCC or Clang.
// ./scan 10000000000            segmented sieve and hierarchical bit set
// ./scan 20000000 --compare     also compare every input and update with
//                               an ordinary sieve and a sorted vector
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
static constexpr U none = std::numeric_limits<U>::max();
static unsigned low(U a) { return __builtin_ctzll(a); } // nonzero only

static std::string decimal(Wide x) {
    std::string s;
    do {
        s.push_back(char('0' + x % 10));
        x /= 10;
    } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

struct Tails {
    // At level j+1, bit i is set iff word i at level j is nonempty.
    std::vector<std::vector<U>> level;
    explicit Tails(U bits) {
        do {
            bits = (bits + 63) / 64;
            level.emplace_back(bits, 0);
        } while (bits > 1);
    }
    U next(U k, unsigned j = 0) const {
        const auto &a = level[j];
        const U i = k >> 6;
        if (i >= a.size()) return none;
        const U w = a[i] & (~U(0) << (k & 63));
        if (w) return (i << 6) + low(w);
        if (j+1 == level.size()) return none;
        const U b = next(i+1, j+1);
        if (b == none) return none;
        return (b << 6) + low(a[b]);
    }
    void put(U k) {
        for (auto &a: level) {
            const U v = U(1) << (k & 63);
            k >>= 6;
            const U t = a[k];
            a[k] = t | v;
            if (t) break;
        }
    }
    void erase(U k) {
        for (auto &a: level) {
            const U v = U(1) << (k & 63);
            k >>= 6;
            a[k] &= ~v;
            if (a[k]) break;
        }
    }
    U insert_strict(U k) {
        U &w = level[0][k >> 6];
        const U mask = U(1) << (k & 63);
        if (w & mask) return k;
        const U ge = w & (U(0) - mask);
        if (ge) {
            w = (w ^ (ge & (U(0) - ge))) | mask;
            return (k & ~U(63)) + low(ge);
        }
        const U old = next(k);
        if (old != none) erase(old);
        put(k);
        return old;
    }
    U count_and_check() const {
        U total = 0;
        for (unsigned j = 0; j < level.size(); ++j) {
            const auto &a = level[j];
            for (U i = 0; i < a.size(); ++i) {
                if (j == 0) total += __builtin_popcountll(a[i]);
                if (j+1 < level.size()) {
                    bool marked = (level[j+1][i/64] >> (i%64)) & 1;
                    if (marked != (a[i] != 0)) throw std::logic_error("summary mismatch");
                }
            }
        }
        return total;
    }
};

struct Entry { U rem, value; };
struct Step { U stride, next, inv, multiplier; };
static std::vector<Step> make_steps(U N) {
    std::vector<Step> steps;
    std::vector<bool> composite(100001);
    for (U p=3; p*p<=N; p+=2) {
        if (composite[p]) continue;
        for (U j=p*p; j*j<=N; j+=2*p) composite[j] = true;
        // Exact division of odd multiples via inversion modulo 2^64.
        U inv=1;
        for (int i=0;i<6;i++) inv *= 2 - p*inv;
        if (inv*p != 1) throw std::logic_error("inverse");
        for (U d=p; d<=N; d*=p)
            steps.push_back({d,d,inv,d==p ? p-1 : p});
    }
    return steps;
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3) return 2;
    U N = std::stoull(argv[1]);
    const bool compare = argc==3 && std::string(argv[2])=="--compare";
    if (N<2 || N>10'000'000'000ULL || (argc==3 && (!compare || N>20'000'000))) return 2;
    std::vector<std::uint32_t> phi, reference;
    if (compare) {
        phi.resize(N+1);
        std::iota(phi.begin(), phi.end(), 0);
        for (U p=2;p<=N;++p) if (phi[p]==p)
            for (U i=p; i<=N; i+=p) phi[i]-=phi[i]/p;
    }
    // Starting at 2 is exact for N>=2, since phi(1)=phi(2)=1.
    Tails tails(N/2+1);
    auto steps=make_steps(N);
    constexpr U span=1<<17;
    std::vector<Entry> block(span);
    Wide total=1;  // phi(1)
    U length=0, primes=0, last=none, ties=0;
    U milestone=20'000'000;
    for (U a=2; a<=N;) {
        const U end=std::min({a+span,N+1,milestone+1});
        for (U n=a;n<end;++n) {
            const unsigned e=low(n);
            block[n-a]={n>>e, U(1)<<(e ? e-1 : 0)};
        }
        for (Step &s:steps) {
            U i=s.next;
            for (;i<end;i+=s.stride) {
                auto &v=block[i-a];
                v.rem*=s.inv;
                v.value*=s.multiplier;
            }
            s.next=i;
        }
        for (U n=a;n<end;++n) {
            auto v=block[n-a];
            const U f = v.value * (v.rem==1 ? 1 : v.rem-1);
            if (!f || f>=n || (n>2 && (f&1))) throw std::logic_error("invalid totient");
            total+=f;
            const U key=f>>1;  // phi=1 maps to zero, every larger value is even
            const U replaced=tails.insert_strict(key);
            if (replaced==none) ++length;
            if (replaced==none || replaced==last) last=key;
            const bool prime=f==n-1;
            primes+=prime;
            if (length!=primes) {
                std::cerr<<"First mismatch "<<n<<" f "<<length<<" pi "<<primes<<"\n";
                return 1;
            }
            if (!prime && key==last) {
                ++ties;
                std::cout<<"Composite terminal tie "<<n<<std::endl;
            }
            if (compare) {
                if (f!=phi[n]) throw std::logic_error("sieve disagreement");
                auto pos=std::lower_bound(reference.begin(),reference.end(),phi[n]);
                U expect=pos==reference.end() ? none : *pos/2;
                if (expect!=replaced) throw std::logic_error("replacement disagreement");
                if (pos==reference.end()) reference.push_back(phi[n]);
                else *pos=phi[n];
                if (length!=reference.size() || last!=reference.back()/2)
                    throw std::logic_error("reference disagreement");
            }
        }
        a=end;
        if (end==N+1 || end==milestone+1) {
            if (length!=tails.count_and_check()) throw std::logic_error("bit count");
            std::cout<<"Through "<<(end-1)<<"  f = pi = "<<primes
                     <<"  sum_phi = "<<decimal(total)<<"  ties = "<<ties<<std::endl;
            if (milestone==20'000'000) milestone=100'000'000;
            else if (milestone==100'000'000) milestone=1'000'000'000;
            else if (milestone==4'000'000'000ULL) milestone=4'200'000'000ULL;
            else if (milestone==4'200'000'000ULL) milestone=5'000'000'000ULL;
            else milestone+=1'000'000'000;
        }
    }
    std::cout<<"All prefixes 2.."<<N<<" passed"<<std::endl;
    if (compare) std::cout<<"All totients and tail updates matched reference"<<std::endl;
}
