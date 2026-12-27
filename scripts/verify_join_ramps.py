"""Independent rational checker of join_ramps.json. No imports from the generator."""
if not __debug__:
    raise RuntimeError("run with standard Python")
from fractions import Fraction as Q
from math import comb
import json
import sys

def need(condition,reason):
    if not condition:
        raise ValueError(reason)

class Ramp:
    def __init__(self,p,r,L,T):
        need(L<T and L<1 and T>0,"empty ramp")
        self.p=p
        self.r=r
        self.L=L
        self.T=T
        self.coef=p*comb(p+r-1,r-1)
        self.tot=self.parts(Q(1))
    def I(self,x):
        p=self.p; r=self.r
        if x<=0:
            return (Q(0),Q(0),Q(0))
        constants=(Q(1),Q(r,p+r),Q(r*(r+1),(p+r)*(p+r+1)))
        if x>=1:
            return constants
        t=(1-x)**p
        u=Q(0)
        out=[]
        for j in range(r+2):
            u+=comb(p+j-1,j)*x**j
            if j>=r-1:out.append(constants[j+1-r]*(1-u*t))
        return tuple(out)
    def parts(self,x):
        L,T=self.L,self.T
        a=self.I(min(L,x))
        b=self.I(min(T,x))
        g=tuple(a[i]+(T*(b[i]-a[i])-b[i+1]+a[i+1])/(T-L) for i in (0,1))
        z=self.I(x)
        return (g,(z[0]-g[0],z[1]-g[1]))
    def value(self,x,g):
        if not (0<x<1):return Q(0)
        y=min(1,max(0,(self.T-x)/(self.T-self.L)))
        return self.coef*x**(self.r-1)*(1-x)**(self.p-1)*(y if g else 1-y)
    def mode(self,g):
        L,T,p,r=self.L,self.T,self.p,self.r
        def decreasing(x):
            B=(r-1)-(p+r-2)*x
            if g:
                return B<=0 or x>=T or (x>=L and B*(T-x)<=x*(1-x))
            return B<=0 and (x>=T or (x>L and B*(x-L)+x*(1-x)<=0))
        a=0; b=10**10
        while a+1<b:
            t=(a+b)//2
            if decreasing(Q(t,10**10)):b=t
            else:a=t
        return Q(a,10**10),Q(b,10**10)

def brackets(p,r,m,row):
    n=2*m+1; d=p+r
    w=Q(m,n)
    a=(Q(n*r,d)-1)/(2*m)
    b=(Q(n*r,d)+1)/(2*m+2)
    if n*r>=d*(p+1):
        need(not row,"unclipped")
        T=Q((n+d)*r,d*(d+1))
        L=Q((d-n)*r,d*(d+1))
        need(L<=0 and T>=1,"linear range")
        t=Ramp(p,r,L,T)
        need(t.tot[0]==(w,w*a),"unclipped moments")
        return a,b,t,t
    need(len(row)==6 and all(abs(t)<=4*10**15 for t in row),"scaled bounds")
    L,U,t1,t2,t3,t4=(Q(t,10**15) for t in row)
    need(L<U<t3<t4<=t1<t2 and U<1 and t3>0,"clipped order")
    z1,z2,z3,z4=[Ramp(p,r,l,t).tot[0] for l,t in ((L,t1),(L,t2),(U,t3),(U,t4))]
    need(z1[0]<w<=z2[0] and z3[0]<w<=z4[0],"mass bounds")
    need(z1[1]>w*a>z4[1],"moment bounds")
    return a,b,Ramp(p,r,L,t3),Ramp(p,r,U,t2)

def cutoff(k,mu,g,s,small,large):
    p=small.p; r=small.r
    for div in (40,80,160,320,640,1280):
        u=Q(1,div)
        x=mu+s*k*u
        if not 0<x<1:continue
        # s=1 controls minus the logarithmic right derivative,
        # s=-1 controls the logarithmic left derivative.
        L,T=(small.L,small.T) if s==1 else (large.L,large.T)
        if (g and x>=T) or (not g and x<=L):continue
        e=Q(r-1)/x-Q(p-1)/(1-x)
        if g and (x>L or (s==1 and x==L)):e-=1/(T-x)
        if not g and (x<T or (s==-1 and x==T)):e+=1/(x-L)
        if max(0,-s*e)**2<(k-1)*(p+r-2):
            return u
    return Q(0)

def check_side(p,r,k,mu,g,s,small,large):
    # The root is concave on a monotone branch if the adverse
    # logarithmic derivatives on that side number at most k-1.
    count=(p-1+int(g)) if s==1 else (r-int(g))
    if count<=k-1:return 'root',0
    zlo=small.mode(g)[0]
    zhi=large.mode(g)[1]
    A=Q(0) if g else max(Q(0),large.L)
    B=min(Q(1),large.T) if g else Q(1)
    dminus,dplus=(mu-A,B-mu) if s==1 else (B-mu,mu-A)
    need(dminus>0 and 0<dplus<k*dminus,"support")
    u1=dplus/k
    u0=max(mu-zhi,zlo-mu,Q(0))
    if u0>=u1:return 'empty',0
    u0=max(u0,cutoff(k,mu,g,s,small,large))
    if u0>=u1:return 'local',0
    need(u0>0 and (mu+k*u0>=zhi if s==1 else mu-k*u0<=zlo),"monotone cap")
    lo,hi=(small,large) if g else (large,small)
    idx=0 if g else 1
    def tail(R,x,sgn):
        a,b=R.parts(x)[idx]
        if sgn<0:return 2*(mu*a-b)
        v,w=R.tot[idx]
        return 2*(w-b-mu*(v-a))
    def left(u):
        return tail(lo,mu-s*u,-s)
    def right(u):
        x=mu+s*k*u
        return tail(hi,x,s)+(k*k-1)*u*u*hi.value(x,g)
    st=[(u0,u1,left(u1),right(u0),0)]
    leaves=0
    while st:
        a,b,x,y,d=st.pop()
        if x>y:
            leaves+=1
            continue
        need(d<60 and leaves<200000,"depth")
        t=(a+b)/2
        l=left(t)
        z=right(t)
        need(l>z,("integral fails",p,r,k,g,s,t))
        st.extend(((t,b,x,z,d+1),(a,t,l,y,d+1)))
    return 'integral',leaves

def check_row(p,r,m,row):
    a,b,lo,hi=brackets(p,r,m,row)
    return [check_side(p,r,k,u,g,s,lo,hi)
        for k,u,g in ((m-1,a,True),(m,b,False)) for s in (1,-1)]

def verify(data,log=False):
    need(type(data) is list and len(data)==3472,"list length")
    counts={"root":0,"empty":0,"local":0,"integral":0}
    idx=0; total=0; largest=0; clipped=0
    for r in (3,4,5):
        for p in range(2,80 if r<5 else 3):
            for m in range((p+r)//2,p+r):
                if (p,r,m) in {(2,3,2),(3,4,3),(2,5,3)}:continue
                row=data[idx]
                need(type(row) is list and len(row) in (3,9) and
                     all(type(x) is int for x in row) and row[:3]==[p,r,m],
                     ("bad data",idx))
                idx+=1
                clipped+=int(len(row)==9)
                try: answers=check_row(p,r,m,row[3:])
                except Exception as exc:raise ValueError((p,r,m)) from exc
                for name,j in answers:
                    counts[name]+=1
                    total+=j
                    largest=max(largest,j)
                if log and (idx%250==0 or p<6):
                    print(idx,p,r,m,total,largest,flush=True)
    need(len(data)==idx,"end of rows")
    print("OK",idx,"clipped",clipped,counts,"leaves",total,"max",largest)

if __name__=='__main__':
    with open("join_ramps.json",encoding="ascii") as handle:
        data=json.load(handle)
    verify(data,'--trace' in sys.argv[1:])
