"""Check the whole list of rational brackets and positive cap integrals."""
if not __debug__:
    raise RuntimeError("run without -O/-OO")
from fractions import Fraction as Q
import json
import sys

def need(condition, reason):
    if not condition:
        raise ValueError(reason)

N = 10**15

class Ramp:
    def __init__(self,p,L,T):
        self.p=p
        self.L=L
        self.T=T
        need(L<T,"ramp order")
        self.tot=self.prefix(1)

    def I(self,x):
        p=self.p
        x=min(Q(1),max(Q(0),x))
        v=(1-x)**p
        y0=1+p*x
        y1=y0+p*(p+1)*x*x/2
        y2=y1+p*(p+1)*(p+2)*x**3/6
        return 1-y0*v, Q(2,p+2)*(1-y1*v), Q(6,(p+2)*(p+3))*(1-y2*v)

    def prefix(self,x):
        L=self.L
        T=self.T
        j=self.I(min(L,x))
        k=self.I(min(T,x))
        return tuple(j[i]+(T*(k[i]-j[i])-(k[i+1]-j[i+1]))/(T-L) for i in (0,1))

    def moments(self,x,g):
        a=self.prefix(x)
        if g:
            return a
        b=self.I(x)
        return b[0]-a[0],b[1]-a[1]

    def value(self,x,g):
        if x<=0 or x>=1:
            return Q(0)
        p=self.p
        mul=min(1,max(0,(self.T-x)/(self.T-self.L)))
        return p*(p+1)*x*(1-x)**(p-1)*(mul if g else 1-mul)

    def mode_bound(self,g):
        L,T,p=self.L,self.T,self.p
        def decreasing(x):
            if g:
                return (p*x>=1 or x>=T or
                        (x>=L and (1-p*x)*(T-x)<=x*(1-x)))
            return (p*x>=1 and (x>=T or
                    (x>L and (1-p*x)*(x-L)+x*(1-x)<=0)))
        # Signs use the right derivative, including at the two knots.
        j=0
        k=10**11
        while j+1<k:
            t=(j+k)//2
            if decreasing(Q(t,10**11)): k=t
            else:j=t
        z=Q(k,10**11)
        need(decreasing(z),"mode endpoint")
        return z

def ramps(p,m,v):
    need(len(v)==6 and all(type(z) is int and abs(z)<=4*N for z in v),
         "integer brackets")
    L,U,r1,r2,r3,r4=(Q(z,N) for z in v)
    need(L<U<r3<r4<=r1<r2 and U<1 and 0<r3,"ordered bounds")
    n=2*m+1
    w=Q(m,n)
    a=(Q(n,p+2)-Q(1,2))/m
    b=(Q(n,p+2)+Q(1,2))/(m+1)
    s1=Ramp(p,L,r1)
    s2=Ramp(p,L,r2)
    s3=Ramp(p,U,r3)
    s4=Ramp(p,U,r4)
    need(s1.tot[0]<w<=s2.tot[0] and s3.tot[0]<w<=s4.tot[0],
         "bracket mass")
    need(s1.tot[1]>w*a>s4.tot[1],"bracket first moment")
    return a,b,Ramp(p,L,r3),Ramp(p,U,r2)

def caps(p,k,mu,g,small,large):
    z=large.mode_bound(g)
    A=0 if g else max(0,large.L)
    B=min(1,large.T) if g else 1
    need(z<mu and (B-mu)<k*(mu-A),"mode or support")
    u0=mu-z
    u1=(B-mu)/k
    need(isinstance(u1,Q),"rational division")
    if u0>=u1:
        return 0
    lo,hi=(small,large) if g else (large,small)
    M,H=hi.moments(1,g)
    def left(u):
        v,w=lo.moments(mu-u,g)
        return 2*(mu*v-w)
    def right(u):
        c=mu+k*u
        v,w=hi.moments(c,g)
        return 2*(H-w-mu*(M-v))+(k*k-1)*u*u*hi.value(c,g)
    stack=[(u0,u1,left(u1),right(u0),0)]
    leaves=0
    while stack:
        a,b,x,y,d=stack.pop()
        if x>y:
            leaves+=1
            continue
        need(d<55 and leaves<100000,("cap interval",p,k,g,a,b))
        t=(a+b)/2
        l=left(t)
        r=right(t)
        need(l>r,("cap central",p,k,g,t))
        stack.extend([(t,b,x,r,d+1),(a,t,l,y,d+1)])
    return leaves

def verify(data,log=False):
    expected=[(p,m) for p in range(3,64) for m in range((p+2)//2,p+2)
              if (p,m)!=(3,2)]
    need(type(data) is list and len(data)==len(expected)==1082,
         "complete list of cases")
    total=0
    pos=0
    high=(0,None)
    for idx,((p,m),row) in enumerate(zip(expected,data)):
        need(type(row) is list and len(row)==8 and all(type(z) is int for z in row)
             and row[:2]==[p,m],("bad row",idx))
        a,b,small,large=ramps(p,m,row[2:])
        for first in [True,False]:
            count=caps(p,m-1 if first else m,a if first else b,first,small,large)
            total+=count
            if count:pos+=1
            if count>high[0]:high=(count,(p,m,first))
        if log and (p<6 or idx%100==0):
            print("row",idx,p,m,total,high,flush=True)
    print("OK",len(expected),"brackets",2*len(expected),"groups",pos,
          "nonempty integrations",total,"leaves, largest",high)
    return total

def main():
    with open("double_ramps.json","r",encoding="ascii") as stream:
        data=json.load(stream)
    verify(data,"--trace" in sys.argv[1:])

if __name__=="__main__":
    main()
