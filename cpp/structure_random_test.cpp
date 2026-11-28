#include <bits/stdc++.h>
using namespace std;
static int cn(const vector<int>&s){int L=s.size(),best=1;for(int p=1;p*2<=L;p++){if(best>1&&(long long)p*(best+1)>L)break;int k=1;while((long long)(k+1)*p<=L){if(memcmp(&s[L-(k+1)*p],&s[L-p],p*sizeof(int))!=0)break;k++;}best=max(best,k);}return best;}
int main(int argc,char**argv){
    long long N=atoll(argv[1]); mt19937_64 rng(atoll(argv[2]));
    long long multi=0,diffchars=0,single=0;
    for(long long it=0;it<N;it++){
        vector<int> s; int kind=rng()%4; int L=8+rng()%90;
        if(kind==0){ for(int i=0;i<L;i++)s.push_back(2+rng()%2); }
        else {
            int bl=2+rng()%10; vector<int> blk; for(int i=0;i<bl;i++)blk.push_back(2+rng()%2);
            int reps=2+rng()%7; for(int r=0;r<reps;r++)for(int x:blk)s.push_back(x);
            int cut=rng()%bl; s.resize(max<int>(4,(int)s.size()-cut));
            if(kind>=2){int pre=rng()%6; vector<int> t; for(int i=0;i<pre;i++)t.push_back(2+rng()%2); t.insert(t.end(),s.begin(),s.end()); s=t;}
            if(kind==3 && !s.empty()){ s[rng()%s.size()]=2+rng()%2; }
        }
        set<int> chars; int cnt=0; vector<int> v=s;
        for(int step=0;step<5000;step++){
            int Lv=v.size(),k=cn(v);
            for(int p=1;p<=Lv;p++){ if((long long)p*(k+1)-1!=Lv)continue; bool per=true; for(int i=0;i+p<Lv;i++) if(v[i]!=v[i+p]){per=false;break;} if(per){chars.insert(v[p-1]);cnt++;} }
            if(k==1)break; v.push_back(k);
        }
        if(cnt==1)single++; if(cnt>=2){multi++; if(chars.size()>=2){diffchars++; printf("two chars: ");for(int x:s)printf("%d",x);printf("\n");}}
    }
    printf("random/structured strings tested: %lld; with exactly 1 one-short step: %lld; >=2 steps: %lld; two different missing chars: %lld\n",N,single,multi,diffchars);
}
