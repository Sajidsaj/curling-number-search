// Forward-uniqueness test: start from every one-short state U = X^k X' (X primitive of length p, X' = X minus last char),
// follow the curling trajectory and look for later one-short steps with a DIFFERENT missing character.
#include <bits/stdc++.h>
using namespace std;
static int cn(const vector<int>&s){int L=s.size(),best=1;for(int p=1;p*2<=L;p++){if(best>1&&(long long)p*(best+1)>L)break;int k=1;while((long long)(k+1)*p<=L){if(memcmp(&s[L-(k+1)*p],&s[L-p],p*sizeof(int))!=0)break;k++;}best=max(best,k);}return best;}
static bool primitive(const vector<int>&x){int p=x.size();for(int d=1;d<p;d++){if(p%d)continue;bool ok=true;for(int i=0;i+d<p;i++)if(x[i]!=x[i+d]){ok=false;break;}if(ok)return false;}return true;}
int main(int argc,char**argv){
    int A=atoi(argv[1]), pmax=atoi(argv[2]), kmax=atoi(argv[3]);
    long long states=0,bad=0,multi=0;
    for(int p=1;p<=pmax;p++){
        long long N=1; for(int i=0;i<p;i++)N*=A;
        for(long long x=0;x<N;x++){
            vector<int> X; long long y=x; for(int i=0;i<p;i++){X.push_back(2+y%A);y/=A;}
            if(!primitive(X))continue;
            for(int k=2;k<=kmax;k++){
                vector<int> U; for(int j=0;j<k+1;j++)U.insert(U.end(),X.begin(),X.end()); U.pop_back();
                if(cn(U)!=k) continue;           // a genuine trajectory state requires cn(U)=k
                states++;
                int c0=U[p-1]; int cnt=1; bool diff=false;
                vector<int> v=U; v.push_back(k);
                for(int step=0;step<3000;step++){
                    int L=v.size(),kk=cn(v);
                    for(int q=1;q<=L;q++){ if((long long)q*(kk+1)-1!=L)continue; bool per=true; for(int i=0;i+q<L;i++)if(v[i]!=v[i+q]){per=false;break;} if(per){cnt++; if(v[q-1]!=c0)diff=true;} }
                    if(kk==1)break; v.push_back(kk);
                }
                if(cnt>=2)multi++;
                if(diff){bad++; if(bad<=5){printf("COUNTEREXAMPLE state: p=%d k=%d X=",p,k);for(int a:X)printf("%d",a);printf("\n");}}
            }
        }
    }
    printf("alphabet size %d, p<=%d, k<=%d: one-short states tested %lld; with a later one-short step %lld; with a later step of DIFFERENT missing char: %lld\n",A,pmax,kmax,states,multi,bad);
}
