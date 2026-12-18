// Asymmetric balanced 1/16-height 4-descent C++20/OpenMP search on BOTH (+W and -W) branches of (11, 8) E_B^((627, 0))!
// On -W branch: |c4/c0|^{1/4} ~ 10.2 => search |s| <= 600, |t| <= 60 (SAME 1.5e9 ops = ~4 seconds, 4x DEEPER in |s|!)
// On +W branch: |c4/c0|^{1/4} ~ 1.8  => search |s| <= 320, |t| <= 160!
#include <iostream>
#include <vector>
#include <cmath>
#include <cstdint>
#include <atomic>
#include <omp.h>
using i128 = __int128_t; using u128 = __uint128_t;
struct Zi { i128 a, b; };
static inline Zi zadd(Zi x, Zi y) { return {x.a+y.a, x.b+y.b}; }
static inline Zi zmul(Zi x, Zi y) { return {x.a*y.a-x.b*y.b, x.a*y.b+x.b*y.a}; }
static uint8_t qr16[16], qr9[9], qr5[5], qr7[7], qr13[13], qr11[11];
void init_qr() {
    for(int i=0;i<16;++i) qr16[(i*i)%16]=1;
    for(int i=0;i<9;++i)  qr9[(i*i)%9]=1;
    for(int i=0;i<5;++i)  qr5[(i*i)%5]=1;
    for(int i=0;i<7;++i)  qr7[(i*i)%7]=1;
    for(int i=0;i<13;++i) qr13[(i*i)%13]=1;
    for(int i=0;i<11;++i) qr11[(i*i)%11]=1;
}
static inline bool is_sq_i128(i128 n, i128 &rt) {
    if(n<0) return false; if(n==0){rt=0;return true;}
    i128 r=(i128)std::sqrt((long double)n);
    while(r*r>n)--r; while((r+1)*(r+1)<=n)++r;
    if(r*r==n){rt=r;return true;} return false;
}
static inline bool is_sq_Zi(Zi z) {
    u128 n=(u128)(z.a*z.a)+(u128)(z.b*z.b);
    if(!qr16[n&15]||!qr5[n%5]||!qr9[n%9]||!qr7[n%7]||!qr13[n%13]||!qr11[n%11]) return false;
    i128 M; if(!is_sq_i128((i128)n,M)) return false;
    if(((M+z.a)&1)!=0) return false;
    i128 u,v; return is_sq_i128((M+z.a)>>1,u)&&is_sq_i128((M-z.a)>>1,v);
}

void run_asym(const char* name, Zi c0, Zi c1, Zi c2, Zi c3, Zi c4, int BS, int BT) {
    std::vector<Zi> tlist;
    for(int tr=-BT;tr<=BT;++tr) for(int ti=-BT;ti<=BT;++ti) if(tr!=0||ti!=0) tlist.push_back({tr,ti});
    int NT=(int)tlist.size();
    std::atomic<bool> found(false); int bsr=0,bsi=0,btr=0,bti=0;
    #pragma omp parallel for schedule(dynamic)
    for(int sr=0;sr<=BS;++sr){
        if(found.load(std::memory_order_relaxed)) continue;
        for(int si=0;si<=BS;++si){
            if(sr==0&&si==0) continue;
            if(found.load(std::memory_order_relaxed)) break;
            Zi s={sr,si}; Zi s2=zmul(s,s),s3=zmul(s2,s),s4=zmul(s2,s2);
            Zi a0=zmul(c0,s4),a1=zmul(c1,s3),a2=zmul(c2,s2),a3=zmul(c3,s);
            for(int k=0;k<NT;++k){
                Zi t=tlist[k];
                Zi val=zadd(zmul(zadd(zmul(zadd(zmul(zadd(zmul(c4,t),a3),t),a2),t),a1),t),a0);
                if(val.a==0&&val.b==0) continue;
                if(is_sq_Zi(val)){
                    if(!found.exchange(true)){bsr=sr;bsi=si;btr=(int)t.a;bti=(int)t.b;}
                    break;
                }
            }
        }
    }
    if(found.load()) std::cout << "JACKPOT_" << name << " s=(" << bsr << "," << bsi << ") t=(" << btr << "," << bti << ")" << std::endl;
    else std::cout << "NONE_" << name << " BS=" << BS << " BT=" << BT << std::endl;
}

int main() {
    init_qr();
    // 1. MINUS-W branch (|c4/c0|^{1/4} ~ 10.2 -> BS=550, BT=55!)
    run_asym("MINUSW", {192,106}, {-1552,6944}, {1728,-4596}, {-38768,-220864}, {2397120,-92950}, 550, 55);
    // 2. PLUS-W branch (|c4/c0|^{1/4} ~ 1.8 -> BS=240, BT=120!)
    run_asym("PLUSW", {-1204,-1767}, {-3540,-12060}, {34404,-84768}, {271800,-125640}, {15120,-17460}, 240, 120);
    return 0;
}
