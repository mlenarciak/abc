// Integer interval upper bound for a jump multiplier. Compile without NDEBUG
// using C++20 with -fsanitize=undefined -fno-sanitize-recover=all.
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>
#ifdef NDEBUG
#error assertions required
#endif
using namespace std;
using Z=int64_t;
using Wide=__int128;
constexpr int shift=44;
constexpr Z e=Z(1)<<shift;
constexpr int modes=96, nsteps=64, cells=11*nsteps, nfft=8192, xx=6144;
constexpr int thn=24, xin=14;
constexpr int xpad=xin/2;
static_assert(nfft==128*nsteps);
Z narrow(Wide x) {
    assert(x>=numeric_limits<Z>::min() && x<=numeric_limits<Z>::max());
    return Z(x);
}
struct I {
    Z l,u;
    I():l(0),u(0){}
    I(Z x,Z y):l(x),u(y){assert(x<=y);}
    static I p(Z x){return I(x,x);}
    static I n(Z x){return p(x*e);}
    Z ab() const{return max(-l,u);}
};
#include "coeff.inc"
const I zero=I::n(0), one=I::n(1), unit(-1,1);
Z fl(Wide n,Z d) {
    assert(d>0);
    Wide q=n/d;
    return narrow(q-(q*d>n));
}
I operator+(I a,I b){return {a.l+b.l,a.u+b.u};}
I operator-(I a){return {-a.u,-a.l};}
I operator-(I a,I b){return {a.l-b.u,a.u-b.l};}
I operator*(I a,I b){
    Wide p=Wide(a.l)*b.l, q=Wide(a.l)*b.u, r=Wide(a.u)*b.l, s=Wide(a.u)*b.u;
    return {narrow(min(min(p,q),min(r,s))>>shift),
            narrow((max(max(p,q),max(r,s))+e-1)>>shift)};
}
I operator*(I a,Z k){assert(k>=0);return {a.l*k,a.u*k};}
I operator/(I a,Z k){assert(k>0);return {fl(a.l,k),-fl(-Wide(a.u),k)};}
I operator/(I a,I b){
    assert(b.l>0);
    return {fl(Wide(a.l)*e,a.l<0?b.l:b.u),
            -fl(-Wide(a.u)*e,a.u<0?b.u:b.l)};
}
struct C{
    I x,y;
    C():x(),y(){}
    C(I a,I b):x(a),y(b){}
};
C operator+(C a,C b){return {a.x+b.x,a.y+b.y};}
C operator-(C a,C b){return {a.x-b.x,a.y-b.y};}
C operator*(C a,I b){return {a.x*b,a.y*b};}
C operator*(C a,C b){return {a.x*b.x-a.y*b.y,a.x*b.y+a.y*b.x};}
C over(C a,I y){
    I d=one+y*y;
    return {(a.x+a.y*y)/d,(a.y-a.x*y)/d};
}
Z isqrt_up(Wide q){
    assert(q>=0 && q<=(Wide(1)<<120));
    if(!q) return 0;
    auto h=(uint64_t)(q>>64);
    int len=h?128-countl_zero(h):64-countl_zero(uint64_t(q));
    Z k=Z(1)<<((len+1)/2);
    for(;;){
        Z m=(k+Z(q/k))/2;
        if(m>=k) break;
        k=m;
    }
    if(Wide(k)*k<q)++k;
    assert(Wide(k-1)*(k-1)<q);
    assert(Wide(k)*k>=q);
    return k;
}
Z upabs(C a){return isqrt_up(Wide(a.x.ab())*a.x.ab()+Wide(a.y.ab())*a.y.ab());}
double show(Z i){return double(i)/e;}
I expi(I x){
    assert(x.ab()<=16*e);
    x=x/32;
    I y=one;
    for(int k=16;k>0;--k)y=one+(x*y)/k;
    y=y+unit;
    for(int j=0;j<5;++j)y=y*y;
    return y;
}
C cis(I x){
    int q=int(fl(Wide(x.l+pi.l/4)*2,pi.l));
    x=x-(q<0?-(pi*(-q)/2):pi*q/2);
    assert(x.ab()*5<4*e);
    C u{one,zero};
    for(int k=16;k>0;--k)u={one-(u.y*x)/k,(u.x*x)/k};
    u.x=u.x+unit;
    u.y=u.y+unit;
    for(int j=0;j<(q%4+4)%4;++j)u={-u.y,u.x};
    return u;
}
I log12(I x){
    assert(x.l>=e&&x.u<=2*e);
    I t=(x-one)/(x+one);
    I a=t*t,s=zero;
    for(int j=15;j>=0;--j)s=one/(2*j+1)+a*s;
    return t*s*2+unit;
}
const I l2=log12(I::n(2));
I logone(Z k){
    assert(k>0);
    int h=0;
    while(k<e){k*=2;--h;}
    I x=I::p(k);
    while(x.u>2*e){x=x/2;++h;}
    return log12(x)+(h<0?-(l2*(-h)):l2*h);
}
I logi(I x){return {logone(x.l).l,logone(x.u).u};}
I tval(I theta){
    C z=cis(theta);
    return logi((one+z.y)/z.x)*2/pi;
}
I coeff[cells][modes],damp[cells+1],omega[xx+xpad+1];
C tw[nfft/2];
int rev[nfft];
void setup(const char*filename){
    ifstream f(filename);
    int r,h,n,b; assert(f>>r>>h>>n>>b);assert(r>0&&r<=modes&&h==nsteps&&n*nsteps==cells&&b==27);
    Z mx=0, mr=0;
    array<I,modes> wt;
    for(int j=0;j<modes;++j)wt[j]=expi(one*(2*j+3)*22/4096);
    for(int i=0;i<cells;++i){
        I a=zero,b=zero;
        for(int j=0;j<r;++j){
            Z x;
            assert(f>>x);
            I q=I::p(x*(e>>27));
            coeff[i][j]=q;
            I r=I::p(q.ab());
            a=a+r;b=b+r*wt[j];
        }
        mx=max(mx,a.u);mr=max(mr,b.u);
    }
    string rest; assert(!(f>>rest));
    assert(mx<=12*e&&mr<=19*e);
    printf("masses %.9f %.9f\n",show(mx),show(mr));
    for(int i=0;i<=cells;++i)damp[i]=expi(-one*i/nsteps);
    for(int i=0;i<=xx+xpad;++i)omega[i]=pi*i/64;
    for(int i=0;i<nfft/2;++i)tw[i]=cis(-pi*2*i/nfft);
    for(int j=0;j<nfft;++j){
        int k=0;
        for(int i=1;i<nfft;i*=2)k=k*2+((i&j)!=0);
        rev[j]=k;
    }
}
void fft(array<C,nfft>&a){
    for(int i=0;i<nfft;++i)if(i<rev[i])swap(a[i],a[rev[i]]);
    for(int n=1;n<nfft;n*=2)
        for(int i=0;i<nfft;i+=2*n)
            for(int j=0;j<n;++j){
                C u=a[i+j], v=a[i+j+n]*tw[j*(nfft/(2*n))];
                a[i+j]=u+v;a[i+j+n]=u-v;
            }
}
Z maxwidth=0;
struct Row{
    I t,var,m2;
    array<C,nfft> val;
    Z width=0,amp0=0;
    int upto=-1;
    array<C,xx+xpad+1> F;
    explicit Row(I th){
        t=tval(th);
        array<C,modes> z;
        for(int j=0;j<modes;++j)z[j]=cis(th*(2*j+3));
        C last;
        var=zero;
        m2=I::n(145)*damp[cells]*2;
        for(int i=0;i<=cells;++i){
            C K{one,zero};
            if(i<cells){
                C q;
                for(int j=0;j<modes;++j)q=q+z[j]*coeff[i][j];
                I amp=expi(q.x);
                K=cis(q.y)*amp;
                m2=m2+amp*damp[i]*2*(i+1)*(i+1)/(nsteps*nsteps*nsteps);
            }
            C diff=K-last;
            last=K;
            val[i]=diff*cis(-(t*i/nsteps))*damp[i];
            var=var+I::p(upabs(val[i]));
        }
        fft(val);
    }
    void fill(int k){
        assert(k<=xx+xpad);
        while(upto<k){
            int i=++upto;
            C a=over(val[i%nfft],t+omega[i])+over(val[(2*nfft-i)%nfft],t-omega[i]);
            maxwidth=max({maxwidth,a.x.u-a.x.l,a.y.u-a.y.l});
            width=max({width,a.x.u-a.x.l,a.y.u-a.y.l});
            amp0=max({amp0,a.x.ab(),a.y.ab()});
            F[i]=a;
        }
    }
};


// Every row of the first interpolation is a linear combination of F values
// at real theta grid nodes. Bound it on the whole frequency axis.
long long tests=0,fine=0;
int maxused=0;
struct Pt{
    Z x,y;
    Wide norm2()const{return Wide(x)*x+Wide(y)*y;}
};
// Inputs are represented by lower endpoints or integer centers. If each
// coordinate error is <= rad, the center of the interpolant is rounded
// down once. Each weight error is <= 1 in grid units.
Z dot_rad(I norm,Z rad,Z amp,int n){
    return 1+((I::p(rad)*norm)+I::p(amp)*n/e).u;
}
Z supremum(deque<Row>& rows,const I (&w)[thn]){
    I norm=zero,var=zero,m2=zero;
    Z t=0;
    array<const C*,thn> F;
    for(int l=0;l<thn;++l){
        I a=I::p(w[l].ab());
        assert(w[l].u-w[l].l<=1);
        norm=norm+a;var=var+a*rows[l].var;m2=m2+a*rows[l].m2;
        t=max(t,rows[l].t.ab());
        F[l]=rows[l].F.data();
    }
    I fineerr=norm*errxi;
    Z chord=(m2*omega[1]*omega[1]/8).u;
    array<Pt,xx+xpad+1> g;
    array<Wide,xx+xpad+1> mag;
    int upto=-1;
    Wide mx=0;
    auto extend=[&](int limit){
        for(int l=0;l<thn;++l)rows[l].fill(limit);
        for(int j=upto+1;j<=limit;++j){
            Wide x=0,y=0;
            for(int l=0;l<thn;++l){
                x+=Wide(w[l].l)*F[l][j].x.l;
                y+=Wide(w[l].l)*F[l][j].y.l;
            }
            g[j]={narrow(x>>shift),narrow(y>>shift)};
            mag[j]=g[j].norm2();
            mx=max(mx,mag[j]);
        }
        upto=limit;
    };
    extend(32);
    int limit=32;
    while(limit<xx){
        Z cur=isqrt_up(mx);
        if(omega[limit].l>t&&Wide(omega[limit].l-t)*cur>=Wide(var.u)*2*e)break;
        limit=min(xx,limit+16);
        if(limit>upto)extend(min(xx,limit+63));
    }
    maxused=max(maxused,limit);
    extend(max(upto,limit+xpad));
    assert(omega[limit].l>t);
    Z rad=0,amp=0;
    for(int l=0;l<thn;++l){
        rad=max(rad,rows[l].width);
        amp=max(amp,rows[l].amp0);
    }
    Z err=dot_rad(norm,rad,amp,thn);
    Z best=isqrt_up(mx)+2*err;
    best=max(best,(var*2/I::p(omega[limit].l-t)).u);
    // Frequency row norm is at most 2, checked once at entry to main.
    Z pred=dot_rad(I::n(2),err,isqrt_up(mx),xin);
    for(int j=0;j<limit;++j){
        ++tests;
        Z thresh=best-2*err-chord;
        if(thresh>=0&&max(mag[j],mag[j+1])<=Wide(thresh)*thresh)continue;
        ++fine;
        Wide bnd=0;
        Pt pts[xin];
        for(int l=0;l<xin;++l)pts[l]=g[abs(j+l+1-xpad)];
        for(const auto& row:freq){
            Wide x=0,y=0;
            for(int l=0;l<xin;++l){
                x+=Wide(row[l].l)*pts[l].x;
                y+=Wide(row[l].l)*pts[l].y;
            }
            Pt p{narrow(x>>shift),narrow(y>>shift)};
            bnd=max(bnd,p.norm2());
        }
        best=max(best,isqrt_up(bnd)+2*pred+fineerr.u);
    }
    return best;
}

I cell(deque<Row>& rows,I th,I step){
    C z=cis(th);
    I mass=cis(th+step).y-z.y;
    assert(mass.l>0);
    I total;
    for(int k=0;k<thn;++k){
        I bound=I::p(supremum(rows,ang[k]))+errth;
        total=total+(z.x-z.y*step*(k+1)/(thn+1))*bound;
    }
    return mass*logi(total*step/thn/mass);
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    setup(argv[1]);
    for (const auto& row:freq){
        I sum;
        for (auto v:row){assert(v.u-v.l<=1);sum=sum+I::p(v.ab());}
        assert(sum.u<=2*e);
    }
    I bound=zero;
    I hi=I::n(6433)/4096;
    I pos=zero;
    for(int d=12;d<=20;++d){
        I step=one/(1<<d);
        I end=hi-step*64;
        deque<Row> rows;
        // Interpolation offsets are -11,...,+12 in units of step.
        for(int k=1-thn/2;k<thn/2;++k)
            rows.emplace_back(pos+(k<0?-(step*(-k)):step*k));
        while(pos.l<end.l){
            rows.emplace_back(pos+step*(thn/2));
            assert(int(rows.size())==thn);
            I incr=cell(rows,pos,step);
            rows.pop_front();
            bound=bound+incr;
            pos=pos+step;
        }
        assert(pos.l==end.l&&pos.u==end.u);
        printf("grid 2^-%d ends %.10f contribution through here %.12f\n",d,show(pos.l),show(bound.u));
        fflush(stdout);
    }
    bound=bound+(one-cis(pos).y)*13;
    printf("max interval width %.3g max index %d cells %lld refined %lld\n",show(maxwidth),maxused,tests,fine);
    printf("C <= %lld / %lld  (%.12f)\n",(long long)bound.u,(long long)e,show(bound.u));
    assert(bound.u<(l2*2-one).l);
    assert(Wide(bound.u)*25000 < Wide(9639)*e);
    puts("PASS");
}
