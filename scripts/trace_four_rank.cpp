// Integer-only certificate on a clipped slice of arbitrary dimension.
// c++ -std=c++17 -O3 -march=native -Wall -Wextra -Werror trace_four_rank.cpp -o check-four
// ./check-four [C W L phase m0 m1 ...]
// Defaults: ./check-four 40 2 8 0 21 21 21 21
// Tests all powers x^a with W*a < C on the layer sum(t_i)=C-1.
// At t, the L roots are i-floor((phase+sum(j*t_j))/r), 0<=i<L.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint32_t;
using Wide = std::uint64_t;
using Vec = std::vector<U>;
using Matrix = std::vector<Vec>;
using Exps = std::vector<int>;
constexpr U P=65521;
constexpr bool prime() {
    for (U j=2; j*j<=P; ++j) if (P%j==0) return false;
    return true;
}
static_assert(prime() && Wide(P)*P < (Wide(1)<<32));
void require(bool ok) {
    if (!ok) throw std::runtime_error("finite rank check failed");
}
U power(U a, U n) {
    U u=1;
    while (n) {
        if (n&1) u=u*a%P;
        a=a*a%P;
        n>>=1;
    }
    return u;
}
int rank(Matrix& A) {
    const int rows=int(A.size()), cols=int(A.at(0).size());
    int pivot=0;
    for (int j=0; j<cols && pivot<rows; ++j) {
        int i=pivot;
        while (i<rows && !A[i][j]) ++i;
        if (i==rows) continue;
        std::swap(A[pivot],A[i]);
        auto& row=A[pivot];
        const U inv=power(row[j],P-2);
        for (int k=j; k<cols; ++k) row[k]=row[k]*inv%P;
        require(row[j]==1);
        for (i=pivot+1; i<rows; ++i) {
            auto& target=A[i];
            if (!target[j]) continue;
            const U factor=P-target[j];
            // (P-1)^2+(P-1) < 2^32.
            for (int k=j; k<cols; ++k)
                target[k]=(target[k]+factor*row[k])%P;
        }
        ++pivot;
    }
    return pivot;
}
int sum(const Exps& t) {
    return std::accumulate(t.begin(),t.end(),0);
}
template <typename F> void enumerate(const Exps& m, int d, F f) {
    Exps a(m.size());
    const auto rec=[&](auto self,int j,int rem)->void {
        if (j==0) {
            if (rem>=0 && rem<m[0]) {
                a[0]=rem;
                f(a);
            }
            return;
        }
        for (a[j]=0; a[j]<m[j] && a[j]<=rem; ++a[j])
            self(self,j-1,rem-a[j]);
    };
    rec(rec,int(m.size())-1,d);
}
// Coefficients of x^a mod prod_{i=0}^{L-1} (x+shift-i).
Matrix remainders(int max_a,int L,int shift) {
    Vec poly(L+1);
    poly[0]=1;
    for (int i=0; i<L; ++i) {
        const U c=(P+shift-i)%P;
        for (int j=i+1; j>0; --j)
            poly[j]=(c*poly[j]+poly[j-1])%P;
        poly[0]=poly[0]*c%P;
    }
    require(poly[L]==1);
    Matrix rem(max_a+1,Vec(L));
    rem[0][0]=1;
    for (int a=1; a<=max_a; ++a) {
        const U factor=P-rem[a-1][L-1];
        for (int j=0; j<L; ++j)
            rem[a][j]=(factor*poly[j]+(j?rem[a-1][j-1]:0))%P;
    }
    for (int a=0; a<L; ++a) require(rem[a][a]==1);
    return rem;
}

int main(int argc,char** argv) {
    int C=40,W=2,L=8,phase=0;
    Exps m{21,21,21,21};
    if (argc>1) {
        require(argc>=7);
        C=std::stoi(argv[1]);
        W=std::stoi(argv[2]);
        L=std::stoi(argv[3]);
        phase=std::stoi(argv[4]);
        m.clear();
        for (int j=5; j<argc; ++j) m.push_back(std::stoi(argv[j]));
    }
    const int r=int(m.size());
    require(r>=2 && r<=100 && C>1 && C<=2000 && W>0 && L>0);
    require(phase>=0 && phase<r);
    for (int mi:m) require(mi>=1 && mi<=1000);
    const int s=C-1;
    require(W<=s && 2*s<=sum(m)-r && L<=s/W);
    const int max_a=s/W;
    std::vector<Exps> Y;
    std::map<Exps,int> index;
    std::vector<Matrix> rem;
    enumerate(m,s,[&](const Exps& t){
        int numerator=phase;
        for (int i=0; i<r; ++i) numerator+=i*t[i];
        index[t]=int(Y.size());
        Y.push_back(t);
        rem.push_back(remainders(max_a,L,numerator/r));
    });
    require(!Y.empty() && Y.size()<1000000);
    const int N=int(Y.size());
    // Each sum below has at most N terms each < P^2.
    require(Wide(N)*P*P < (Wide(1)<<63));
    std::cout<<"Layer size "<<N<<std::endl;
    Matrix choose(s+1,Vec(s+1));
    for (int n=0; n<=s; ++n) {
        choose[n][0]=1;
        for (int k=1; k<=n; ++k)
            choose[n][k]=(choose[n-1][k-1]+choose[n-1][k])%P;
    }
    Matrix values(N);
    Exps start(max_a+2);
    for (int a=L; a<=max_a; ++a) {
        enumerate(m,s-W*a,[&](const Exps& k){
            for (int z=0; z<N; ++z) {
                U value=1;
                for (int j=0; j<r; ++j) value=value*choose[Y[z][j]][k[j]]%P;
                values[z].push_back(value);
            }
        });
        start[a+1]=int(values[0].size());
    }
    const int cols=start.back();
    require(cols>0 && cols<=100000);
    std::cout<<"High coefficient count "<<cols<<std::endl;
    // Each transition moves one unit from i to j in a composition.
    std::vector<std::vector<Exps>> move(r,std::vector<Exps>(r,Exps(N,-1)));
    for (int z=0; z<N; ++z) {
        for (int j=1; j<r; ++j) for (int i=0; i<j; ++i) {
            Exps t=Y[z];
            if (--t[i]>=0 && ++t[j]<m[j]) move[i][j][z]=index.at(t);
        }
    }

    Matrix mat;
    for (int n=s; n>s-W*(L-1); --n) {
        enumerate(m,n,[&](const Exps& incoming){
            Exps base(r);
            std::vector<std::pair<int,int>> directions;
            for (int j=0; j<r; ++j) {
                int need=incoming[j];
                for (int i=j-1; i>=0 && need>0; --i) {
                    const int take=std::min(need,m[i]-1-incoming[i]-base[i]);
                    require(take>=0);
                    for (int k=0; k<take; ++k) directions.emplace_back(i,j);
                    base[i]+=take;
                    need-=take;
                }
                if (need) return; // unavailable donors
            }
            require(int(directions.size())==n && sum(base)==n);
            for (int j=r-1; j>=0; --j) {
                const int add=std::min(s-sum(base),m[j]-1-incoming[j]-base[j]);
                require(add>=0);
                base[j]+=add;
                require(base[j]+incoming[j]<m[j]);
            }
            require(sum(base)==s);

            // Apply ordinary n-th mixed forward difference on the layer.
            Vec diff(N);
            diff[index.at(base)]=1;
            for (auto [i,j]:directions) {
                Vec next(N);
                for (int z=0; z<N; ++z) {
                    if (!diff[z]) continue;
                    const int y=move[i][j][z];
                    require(y>=0);
                    next[y]=(next[y]+diff[z])%P;
                    next[z]=(next[z]+P-diff[z])%P;
                }
                diff.swap(next);
            }

            // An n-th difference annihilates the coefficient of x^i
            // whenever its degree bound s-W*i is strictly smaller than n.
            for (int i=0; i<L; ++i) {
                if (s-W*i>=n) continue;
                std::vector<Wide> row(cols);
                for (int z=0; z<N; ++z) {
                    if (!diff[z]) continue;
                    const auto& v=values[z];
                    for (int a=L; a<=max_a; ++a) {
                        const Wide factor=diff[z]*rem[z][a][i]%P;
                        if (!factor) continue;
                        for (int k=start[a]; k<start[a+1]; ++k)
                            row[k]+=factor*v[k];
                    }
                }
                Vec reduced(cols);
                for (int j=0; j<cols; ++j) reduced[j]=U(row[j]%P);
                mat.push_back(std::move(reduced));
            }
        });
    }
    std::cout<<"Matrix "<<mat.size()<<" x "<<cols<<" over F_"<<P<<std::endl;
    if (argc==1) require(mat.size()==10080 && cols==9420);
    int rk=rank(mat);
    std::cout<<"Rank "<<rk<<std::endl;
    require(rk==cols);
    std::cout<<"PASS"<<std::endl;
}
