"""Hull Thm 5.30: |SC(n)| via exact integer sets, up to time budget (TMAX s).
Compares with B(n)=sum_{s<n} p2(s) (upper bound) and q(n-1) (partitions into parts (p-1)/2, p odd prime; lower bound)."""
import time, math
from math import comb, log, sqrt
T0=time.time(); TMAX=60; NMAX=200
SC={1:{2}}; sizes={1:1}
n=2
while n<=NMAX and time.time()-T0<TMAX:
    S={2*comb(2*n,n-1)}
    for k in range(1,n):
        a=comb(2*n-2*k,n-k); b=comb(2*n-2*k+1,n-k)
        for s in SC[k]:
            S.add(a*s); S.add(b*s)
    SC[n]=S; sizes[n]=len(S); n+=1
N=n-1
tt=time.time()-T0
# p2 coefficients
M=N+1
p2=[1]+[0]*M
for m in range(1,M+1):
    for _ in range(2):
        for i in range(m,M+1): p2[i]+=p2[i-m]
B=[0]*(N+1)
for k in range(1,N+1): B[k]=sum(p2[:k])
# primes
def isp(x):
    if x<2: return False
    i=2
    while i*i<=x:
        if x%i==0: return False
        i+=1
    return True
A=[(p-1)//2 for p in range(3,4*N+10) if isp(p)]
A=[a for a in A if a<=N]
q=[1]+[0]*N
for a in A:
    for i in range(a,N+1): q[i]+=q[i-a]
book=[1,3,7,13,24,39,62,97,147,215,312,440,617,851,1161]
print("N=",N,"time sets %.1fs"%tt)
print("book match n=1..15:",[sizes[i] for i in range(1,16)]==book)
print("q<=|SC|<=B all n:",all(q[n-1]<=sizes[n]<=B[n] for n in range(1,N+1)))
print("n |SC| B ratio=|SC|/B ln/sqrt(n) ln/n |SC|/|SC(n-1)| q(n-1)")
for n in range(1,N+1):
    if n<=15 or n%5==0 or n==N:
        s=sizes[n]; r=s/sizes[n-1] if n>1 else float('nan')
        print(n,s,B[n],"%.4f"%(s/B[n]),"%.4f"%(log(s)/sqrt(n)),"%.4f"%(log(s)/n),"%.4f"%r,q[n-1])
print("total time %.1fs"%(time.time()-T0))
