cn(v)={my(L=#v,best=1,k,ok);for(p=1,L\2,k=1;while((k+1)*p<=L,ok=1;for(i=1,p,if(v[L+1-i]!=v[L+1-i-k*p],ok=0;break));if(!ok,break);k++);if(k>best,best=k));best}
tl(v)={my(t=0,k);while(1,k=cn(v);if(k==1,return(t));v=concat(v,[k]);t++)}
\\ rotten/doubly-rotten counts among all strings of length M over {2,3} (brute force)
rotall(M)={my(r=0,d=0,v,t,t2,t3);for(x=0,2^M-1,v=vector(M,i,2+bittest(x,i-1));t=tl(v);t2=tl(concat([2],v));t3=tl(concat([3],v));if(t2<t||t3<t,r++;if(t2<t&&t3<t,d++)));[r,d]}
\\ class: all strings whose last #T0 entries are T0, prefix length b
rotclass(T0,b)={my(r=0,d=0,v,t,t2,t3);for(x=0,2^b-1,v=concat(vector(b,i,2+bittest(x,i-1)),T0);t=tl(v);t2=tl(concat([2],v));t3=tl(concat([3],v));if(t2<t||t3<t,r++;if(t2<t&&t3<t,d++)));[r,d]}
