#include <bits/stdc++.h>
using namespace std;
// Refined exact search for Omega(n). Rigorous basis (Lemma A/B in the write-up):
//  A: if Q is any prefix and cn(QS)>cn(S) then S has a period p with p*(cn(S)+1) <= |S|+|Q|.
//  B: moreover, if p<=|S| then the char of Q adjacent to S equals S[p-1]; if p>|S| then |Q|>=|S|+2.
// So child c (char prepended next to T) is "dangerous" only through such (step r, period p).
static int N; static long long nodes=0;
static int best=0; static unsigned long long bestCount=0; static unsigned char bestS[200]; static int bestLen=0;
static unsigned char buf[8000]; static int pi_[8000];
static inline int curl(const unsigned char*s,int L){
    int best=1;
    for(int p=1;p*2<=L;p++){
        if(best>1 && p*(best+1)>L) break;
        int k=1;
        while((k+1)*p<=L){ if(memcmp(s+L-(k+1)*p,s+L-p,p)!=0)break; k++; }
        if(k>best)best=k;
    }
    return best;
}
static inline void push(int L,unsigned char ch){
    buf[L]=ch; if(L==0){pi_[0]=0;return;}
    int k=pi_[L-1]; while(k>0&&buf[k]!=ch)k=pi_[k-1];
    if(buf[k]==ch)k++; pi_[L]=k;
}
// returns tail; dang[c] for c=2,3
static int traj(const unsigned char*T,int m,int b,bool dang[4]){
    for(int i=0;i<m;i++)push(i,T[i]);
    int L=m,t=0; dang[2]=dang[3]=false;
    while(true){
        int cn=curl(buf,L);
        if((long long)(L+1)*(cn+1) <= (long long)L+b){dang[2]=dang[3]=true;}
        {
            int bd=pi_[L-1];
            while(true){
                int p=L-bd;
                if((long long)p*(cn+1)>(long long)L+b)break;
                unsigned char c=buf[p-1]; if(c==2||c==3)dang[c]=true;
                if(bd==0)break; bd=pi_[bd-1];
            }
        }
        if(cn==1)break;
        push(L,cn);L++;t++;
    }
    return t;
}
static unsigned char cur[200];
static inline void cand(int t,int m,unsigned long long mult){ if(t>best){best=t;bestLen=m;memcpy(bestS,cur+200-m,m);bestCount=mult;} else if(t==best){bestCount+=mult;} }
static void rec(int m,int b){
    nodes++;
    unsigned char T[200]; memcpy(T,cur+200-m,m);
    bool d[4]; int t=traj(T,m,b,d);
    if(b==0){cand(t,m,1);return;}
    { int neutral=(d[2]?0:1)+(d[3]?0:1); if(neutral) cand(t,m,(unsigned long long)neutral<<(b-1)); }          // some child is neutral => tail t is attained
    for(int c=2;c<=3;c++) if(d[c]){cur[200-m-1]=c;rec(m+1,b-1);}
}
int main(int argc,char**argv){
    int a=atoi(argv[1]),bb=atoi(argv[2]);
    for(N=a;N<=bb;N++){
        best=0;bestCount=0;nodes=0;
        for(int c=2;c<=3;c++){cur[199]=c;rec(1,N-1);}
        printf("n=%d Omega=%d count_of_maximal_strings=%llu nodes=%lld witness(len %d): ",N,best,bestCount,nodes,bestLen);
        for(int i=0;i<bestLen;i++)putchar('0'+bestS[i]); putchar('\n'); fflush(stdout);
    }
}
