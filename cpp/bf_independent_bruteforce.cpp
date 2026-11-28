// Independent naive brute force: for a fixed suffix T0, enumerate ALL prefixes P (no pruning, no lemma).
#include <bits/stdc++.h>
using namespace std;
static int cn(const vector<int>&s){
    int L=s.size(),best=1;
    for(int p=1;p<=L;p++){
        int k=1;
        while((long long)(k+1)*p<=L){
            bool ok=true;
            for(int i=0;i<p;i++) if(s[L-1-i]!=s[L-1-i-k*p]){ok=false;break;}
            if(!ok)break; k++;
        }
        if(k>best)best=k;
    }
    return best;
}
static int tail(vector<int> s){ int t=0; while(true){int k=cn(s); if(k==1)return t; s.push_back(k); t++; if(t>5000)return 99999;} }
int main(int argc,char**argv){
    int M=atoi(argv[1]); string T0=argv[2]; int d=T0.size(); int b=M-d;
    long long rot=0,dbl=0;
    for(long long x=0;x<(1LL<<b);x++){
        vector<int> S; S.reserve(M);
        for(int i=0;i<b;i++) S.push_back(2+((x>>i)&1));
        for(char c:T0) S.push_back(c-'0');
        int t=tail(S);
        vector<int> U=S; U.insert(U.begin(),2); int t2=tail(U);
        U=S; U.insert(U.begin(),3); int t3=tail(U);
        bool r2=t2<t, r3=t3<t;
        if(r2||r3)rot++; if(r2&&r3)dbl++;
    }
    printf("%lld %lld\n",rot,dbl);
}
