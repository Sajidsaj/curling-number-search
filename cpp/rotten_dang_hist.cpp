#include <bits/stdc++.h>
static int stepsFlag=0; static long long hist[4];
using namespace std;
// Refined exact search for Omega(n). Rigorous basis (Lemma A/B in the write-up):
//  A: if Q is any prefix and cn(QS)>cn(S) then S has a period p with p*(cn(S)+1) <= |S|+|Q|.
//  B: moreover, if p<=|S| then the char of Q adjacent to S equals S[p-1]; if p>|S| then |Q|>=|S|+2.
// So child c (char prepended next to T) is "dangerous" only through such (step r, period p).
static int N; static long long nodes=0;
static int best=0; static unsigned char bestS[200]; static int bestLen=0;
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
        bool stepD=false;
        if((long long)(L+1)*(cn+1) <= (long long)L+b){dang[2]=dang[3]=true;stepD=true;}
        {
            int bd=pi_[L-1];
            while(true){
                int p=L-bd;
                if((long long)p*(cn+1)>(long long)L+b)break;
                unsigned char c=buf[p-1]; if(c==2||c==3){dang[c]=true;stepD=true;}
                if(bd==0)break; bd=pi_[bd-1];
            }
        }
        if(stepD)stepsFlag++;
        if(cn==1)break;
        push(L,cn);L++;t++;
    }
    return t;
}

static unsigned char cur[200];
static long long cntVis=0,cntRot=0,cntDbl=0,nodes2=0,bothD=0,oneD=0,noneD=0,d2only=0;
static void rec2(int m,int b){
    nodes2++;
    unsigned char T[200]; memcpy(T,cur+200-m,m);
    stepsFlag=0; bool d[4]; int t=traj(T,m,b,d);
    if(b==1){
        hist[stepsFlag>=3?3:stepsFlag]++;
        cntVis++;
        if(d[2]&&d[3])bothD++; else if(d[2]||d[3])oneD++; else noneD++;
        if(d[2]&&!d[3])d2only++;
        bool r2=false,r3=false;
        for(int c=2;c<=3;c++) if(d[c]){
            unsigned char U[201]; U[0]=c; memcpy(U+1,T,m);
            bool dd[4]; int tc=traj(U,m+1,0,dd);
            if(tc<t){ if(c==2)r2=true; else r3=true; }
        }
        if(r2||r3)cntRot++;
        if(r2&&r3)cntDbl++;
        return;
    }
    for(int c=2;c<=3;c++) if(d[c]){cur[200-m-1]=c;rec2(m+1,b-1);}
}
int main(int argc,char**argv){
    int a=atoi(argv[1]), bb=atoi(argv[2]);
    for(int M=a;M<=bb;M++){
        cntVis=cntRot=cntDbl=nodes2=bothD=oneD=noneD=d2only=0; hist[0]=hist[1]=hist[2]=hist[3]=0;
        for(int c=2;c<=3;c++){cur[199]=c;rec2(1,M);}
        printf("steps-with-danger histogram [0,1,2,>=3]: %lld %lld %lld %lld | ",hist[0],hist[1],hist[2],hist[3]);printf("M=%d rotten=%lld doubly=%lld visited=%lld both_dangerous=%lld one_dangerous=%lld (of which only-2: %lld) none=%lld\n",M,cntRot,cntDbl,cntVis,bothD,oneD,d2only,noneD);
        fflush(stdout);
    }
}
