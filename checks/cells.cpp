// Count only primes congruent to 1 modulo s inside full grid cells.
// One band [D,H] per call. Each cell is (i*W, (i+1)*W].
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U = std::uint64_t;

struct Step { U p, next; };

static void band(U D, U H, U s, U W) {
    if (W%s || (11*W+2)*(11*W+2)>4*D) throw std::logic_error("width");
    U first = D/W-11, stop=H/W, m=W/s;
    std::vector<Step> steps;
    if (H>700000000000ULL || first*W<9000000000ULL) throw std::logic_error("range");
    std::vector<bool> composite(840000);
    for (U p=2;p*p<=H;++p) {
        if (composite[p]) continue;
        for (U t=p*p;t<=H/t;t+=p) composite[t]=true;
        if (s%p==0) continue;
        U u=1;
        while ((u*p)%s!=1) ++u;
        // For n = 1 + s*j divisible by p, j is (u*p-1)/s modulo p.
        U j0=(u*p-1)/s;
        U j=j0+((first*m-j0+p-1)/p)*p;
        if (j<first*m || j>=first*m+p || (s*j+1)%p) throw std::logic_error("start");
        steps.push_back({p,j});
    }

    U batch=262144/m, least=m+1, where=0, sum=0;
    U rolling=0, ring[10]={}, least10=10*m+1, left10=0;
    std::vector<unsigned char> keep(batch*m);
    for (U i=first;i<stop;) {
        U r=std::min(stop,i+batch), lo=i*m, hi=r*m;
        std::fill(keep.begin(),keep.begin()+(hi-lo),1);
        for (Step &q:steps) {
            U j=q.next;
            for (;j<hi;j+=q.p) keep[j-lo]=0;
            q.next=j;
        }
        for (;i<r;++i) {
            auto start=keep.begin()+(i*m-lo);
            U count=std::accumulate(start,start+m,U(0));
            if (count<least) { least=count; where=i*W; }
            sum+=count;
            rolling=rolling-ring[i%10]+count;
            ring[i%10]=count;
            if (i>=first+9 && rolling<least10) {
                least10=rolling;
                left10=(i-9)*W;
            }
        }
    }
    std::cout<<"D "<<D<<" H "<<H<<" modulus "<<s<<" width "<<W
             <<" cells "<<stop-first<<" count "<<sum
             <<" min "<<least<<" first_left "<<where
             <<" min10 "<<least10<<" left10 "<<left10<<std::endl;
    if (least<250 || least10<3000) throw std::logic_error("insufficient");
}

int main() {
    band( 10000000000ULL, 40000000000ULL, 6,18180);
    band( 40000000000ULL,100000000000ULL,12,36360);
    band(100000000000ULL,180000000000ULL,18,57492);
    band(180000000000ULL,500000000000ULL,30,77130);
    band(500000000000ULL,700000000000ULL,42,128520);
}
