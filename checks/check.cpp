// Independent finite checks, including the dyadic leaf formula.
// Usage: c++ -O2 -std=c++17 checks/check.cpp -o /tmp/check49
//        /tmp/check49 10000000
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
#include <string>
using std::vector;

struct PrefixMax {
    vector<int> tree;
    explicit PrefixMax(int n) : tree(n+1) {}
    int below(int k) const {
        int ans = 0;
        for (--k; k>0; k-=k&-k) ans = std::max(ans,tree[k]);
        return ans;
    }
    void record(int k,int score) {
        for (; k < int(tree.size()); k+=k&-k) tree[k] = std::max(tree[k],score);
    }
};

int insert_strict(vector<int>& tails,int t) {
    auto pos = std::lower_bound(tails.begin(),tails.end(),t);
    const int length=1+int(pos-tails.begin());
    if (pos==tails.end()) tails.push_back(t);
    else *pos=t;
    return length;
}

int main(int argc,char**argv) {
    const int N = argc==2 ? std::stoi(argv[1]) : 1000000;
    if (N<2 || N>100000000) return 2;
    vector<int> phi(N+1),pi(N+1);
    std::iota(phi.begin(),phi.end(),0);
    for(int p=2;p<=N;++p) if(phi[p]==p)
        for(int j=p;j<=N;j+=p) phi[j]-=phi[j]/p;
    auto prime=[&](int n){return n>=2 && phi[n]==n-1;};
    for(int n=2;n<=N;++n) pi[n]=pi[n-1]+int(prime(n));

    PrefixMax dp(N);
    vector<int> all,dyadic;
    int leaves=0, dyadicCount=0, ties=0, lastTie=0, emptySquares=0;
    int maxLeafExcess=0, lastPrime=0;
    insert_strict(all,phi[1]);
    for(int n=2;n<=N;++n) {
        int ending=insert_strict(all,phi[n]);
        if(int(all.size())!=pi[n]){
            std::cerr<<"First unequal prefix N="<<n<<"\n"; return 1;
        }
        if(prime(n)) lastPrime=n;
        else {
            const int t=phi[n];
            // Max of pi(phi(first)) plus length over all composite
            // strict chains ending at n. Query before the update excludes ties.
            int score=1+std::max(pi[t],dp.below(t));
            if(score!=ending) {
                std::cerr<<"Composite DP and LIS endpoint disagree at "<<n<<"\n";
                return 1;
            }
            if(score>pi[n]){
                std::cerr<<"Local inequality violated at "<<n<<"\n";return 1;
            }
            if(score==pi[n]) {
                ++ties;lastTie=n;
                std::cout<<"Composite terminal tie at "<<n<<"\n";
            }
            dp.record(t,score);
            // For each dyadic point, test whether a smaller aligned
            // interval is inside it using the exact prime-count table.
            const int pow2=n&-n;
            const int p=n/pow2;
            if(pow2>1 && prime(p) && p!=2){
                ++dyadicCount;
                insert_strict(dyadic,t);
                bool leaf=true;
                for(int scale=2;scale<pow2;scale*=2)
                    if(pi[scale*p-1]!=pi[scale*(p-1)]) {leaf=false;break;}
                leaves+=int(leaf);
            }
        }
        if(int(dyadic.size())!=leaves){
            std::cerr<<"Dyadic mismatch at "<<n<<"\n";return 1;
        }
        maxLeafExcess=std::max(maxLeafExcess,leaves-pi[n]);
        if(prime(n) && n<=N/n && pi[n*n]==pi[n*n-n]) ++emptySquares;
    }
    std::cout<<"All integer prefixes 2.."<<N<<" passed\n"
             <<"pi(N) = f(N) = "<<all.size()<<", last prime = "<<lastPrime<<"\n"
             <<"Composite endpoints matching pi(n) in local DP = "<<ties
             <<", last such endpoint = "<<lastTie<<"\n"
             <<"Dyadic points = "<<dyadicCount<<", leaves = strict dyadic LIS = "
             <<leaves<<", max nonnegative leaf excess = "<<maxLeafExcess<<"\n"
             <<"Empty prime-square windows = "<<emptySquares<<"\n";
    if (N>=10000000) {
        const int b=10000000;
        const int s3=pi[b/2]+pi[b/4]+pi[b/8],s4=s3+pi[b/16];
        std::cout<<"At B=10000000: pi(B)="<<pi[b]<<", S3="<<s3<<", S4="<<s4<<"\n";
        if(pi[b]-s3!=36525 || pi[b]-s4!=-14461 || lastTie!=121) return 1;
    }
    return 0;
}
