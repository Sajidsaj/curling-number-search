// Case (1b): one-short state U (p,k), later period q with p∤q, q<=|U|, U has period q, and V=U w q-periodic.
// For each (U,q) count how many consecutive appended numbers of the REAL dynamics agree with the forced periodic continuation.
#include <bits/stdc++.h>
using namespace std;
static int cn(const vector<int>&s){int L=s.size(),best=1;for(int p=1;p*2<=L;p++){if(best>1&&(long long)p*(best+1)>L)break;int k=1;while((long long)(k+1)*p<=L){if(memcmp(&s[L-(k+1)*p],&s[L-p],p*sizeof(int))!=0)break;k++;}best=max(best,k);}return best;}
static bool primitive(const vector<int>&x){int p=x.size();for(int d=1;d<p;d++){if(p%d)continue;bool ok=true;for(int i=0;i+d<p;i++)if(x[i]!=x[i+d]){ok=false;break;}if(ok)return false;}return true;}
int main(int argc,char**argv){
    int A=atoi(argv[1]), pmax=atoi(argv[2]), kmax=atoi(argv[3]);
    long long states=0,cands=0,found=0; map<int,long long> agree; vector<string> best;
    int bestj=-1;
    for(int p=2;p<=pmax;p++){
        long long N=1; for(int i=0;i<p;i++)N*=A;
        for(long long x=0;x<N;x++){
            vector<int> X; long long y=x; for(int i=0;i<p;i++){X.push_back(2+y%A);y/=A;}
            if(!primitive(X))continue;
            for(int k=2;k<=kmax;k++){
                vector<int> U; for(int j=0;j<k+1;j++)U.insert(U.end(),X.begin(),X.end()); U.pop_back();
                if(cn(U)!=k) continue; states++;
                int L=U.size();
                for(int q=p+1;q<=L;q++){
                    if(q%p==0) continue;
                    bool per=true; for(int i=0;i+q<L;i++) if(U[i]!=U[i+q]){per=false;break;}
                    if(!per) continue;
                    cands++;
                    // forced continuation vs real dynamics
                    vector<int> v=U; int j=0; bool foundOS=false;
                    while(true){
                        { int Lv=v.size(); int kv=cn(v); if(kv>=1 && (long long)q*(kv+1)-1==Lv){ foundOS=true; } }
                        int forced=v[v.size()-q];      // V[|v|] = V[|v|-q]
                        int real=cn(v);
                        if(real!=forced)break;
                        v.push_back(real); j++;
                        if(j>400)break;
                    }
                    agree[j]++; if(foundOS){found++; if(found<=5){string s2;for(int a:X)s2+=char('0'+a);printf("FOUND later one-short with q!=p: X=%s k=%d q=%d after %d steps\n",s2.c_str(),k,q,j);}}
                    if(j>bestj){bestj=j;best.clear();}
                    if(j==bestj&&best.size()<3){string s;for(int a:X)s+=char('0'+a);best.push_back("X="+s+" k="+to_string(k)+" q="+to_string(q));}
                }
            }
        }
    }
    printf("alphabet %d p<=%d k<=%d: one-short states %lld, case-(1b) candidates (U has period q, p∤q) %lld\n",A,pmax,kmax,states,cands);
    printf("number of consecutive agreeing appended numbers -> count:"); for(auto&kv:agree)printf(" %d:%lld",kv.first,kv.second); printf("\n");
    printf("later one-short states with period q!=p (case 1b) FOUND: %lld\n",found); printf("max agreement %d, e.g.",bestj); for(auto&s:best)printf(" [%s]",s.c_str()); printf("\n");
}
