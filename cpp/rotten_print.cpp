#include <bits/stdc++.h>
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
static long long cntVis=0,cntRot=0,cntDbl=0,nodes2=0; static FILE*fout=NULL;
static void rec2(int m,int b){
    nodes2++;
    unsigned char T[200]; memcpy(T,cur+200-m,m);
    bool d[4]; int t=traj(T,m,b,d);
    if(b==1){
        cntVis++;
        bool r2=false,r3=false;
        for(int c=2;c<=3;c++) if(d[c]){
            unsigned char U[201]; U[0]=c; memcpy(U+1,T,m);
            bool dd[4]; int tc=traj(U,m+1,0,dd);
            if(tc<t){ if(c==2)r2=true; else r3=true; }
        }
        if((r2||r3)&&fout){for(int i=0;i<m;i++)fputc('0'+T[i],fout);fputc('\n',fout);}
        if(r2||r3)cntRot++;
        if(r2&&r3)cntDbl++;
        return;
    }
    for(int c=2;c<=3;c++) if(d[c]){cur[200-m-1]=c;rec2(m+1,b-1);}
}

int main(int argc,char**argv){
    // modes: print M d i0 i1 outfile  |  class M T0string
    if(strcmp(argv[1],"print")==0){
        int M=atoi(argv[2]), d=atoi(argv[3]); long long i0=atoll(argv[4]), i1=atoll(argv[5]);
        fout=fopen(argv[6],"a");
        for(long long idx=i0;idx<i1;idx++){
            for(int j=0;j<d;j++)cur[200-d+j]=2+((idx>>j)&1);
            rec2(d,M+1-d);
        }
        fclose(fout);
        printf("rotten=%lld doubly=%lld\n",cntRot,cntDbl);
    } else {
        int M=atoi(argv[2]); const char*ts=argv[3]; int d=strlen(ts);
        for(int i=0;i<d;i++)cur[200-d+i]=ts[i]-'0';
        rec2(d,M+1-d);
        printf("%lld %lld\n",cntRot,cntDbl);
    }
}
