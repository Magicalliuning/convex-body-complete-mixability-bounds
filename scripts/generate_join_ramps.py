"""Integer generation of the clipped cases for BETA_GROUPS.md."""
if not __debug__:
    raise RuntimeError("do not use optimized Python")
from math import comb
import json

N=10**15
def cases():
    for r in (3,4,5):
        for p in range(2,80 if r!=5 else 3):
            for m in range((p+r)//2,p+r):
                if (p,r,m) in ((2,3,2),(3,4,3),(2,5,3)):continue
                yield p,r,m

def build(p,r,m):
    n=2*m+1
    d=p+r
    # If the mass-selected linear multiplier does not clip, no search.
    if n*r>=d*(p+1):
        return []
    pow0=N**p
    Z=2*n*d*(d+1)
    C=Z*pow0*N**(r+1)
    w=C*m//n
    wa=C*(n*r-d)//(2*n*d)
    m1=r*C//d
    m2=r*(r+1)*C//(d*(d+1))
    coeff=[comb(p+j-1,j)*N**(r+1-j) for j in range(r+2)]
    def fun(j):
        if j<=0:return -j*w,-j*wa,-w,-wa
        if j>=N:
            F=C; G=m1; H=m2
        else:
            s=1; A=0
            for i in range(r):
                A+=coeff[i]*s
                s*=j
            B=A+coeff[r]*s
            E=B+coeff[r+1]*s*j
            t=(N-j)**p
            F=C-Z*A*t
            G=m1-(Z*r//d)*B*t
            H=m2-2*n*r*(r+1)*E*t
        return j*(F-w)-N*G,j*(G-wa)-N*H,F-w,G-wa
    def cert(l,t,pad):
        L=l-pad; U=l+pad
        R=t-32*pad; V=t+32*pad
        if R<=U or R<=0:return None
        fL=fun(L); fU=fun(U); fR=fun(R); fV=fun(V)
        if not(fU[2]<0 and fR[2]>0 and fR[0]<fU[0] and fV[0]>fL[0]):return None
        def root(j,plus):
            fj=fun(j)
            s=R; y=V
            while y>s+1:
                z=(s+y)//2
                if fun(z)[0]<fj[0]:s=z
                else:y=z
            return s,y,fun(s)[1]>fj[1] if plus else fun(y)[1]<fj[1]
        r1,r2,ok1=root(L,True)
        r3,r4,ok2=root(U,False)
        if ok1 and ok2 and r4<=r1:
            return [L,U,r1,r2,r3,r4]
    for start in range(2):
        if start==0:
            l=((r-4)*N+N*p//m)//p
            t=((2*r+1)*N-2*N*p//m)//p
        else:
            l=-N//p
            t=(r+3)*N//p
        for _ in range(28):
            a,b,e,g=fun(l)
            c,d0,f,h=fun(t)
            det=e*h-f*g
            if det==0:break
            dl=((f*(b-d0)-h*(a-c))//det)
            dt=((e*(b-d0)-g*(a-c))//det)
            if l+dl>=t+dt or l+dl<-3*N or t+dt>4*N:break
            l+=dl
            t+=dt
            if abs(dl)+abs(dt)<=2:break
        for pad in (64,512,8192):
            out=cert(l,t,pad)
            if out:return out
    low=-2*N;high=r*N//(p+r)
    for _ in range(55):
        l=(low+high)//2
        a,b,_,_=fun(l)
        lo=l;hi=4*N
        while hi>lo+1:
            t=(lo+hi)//2
            if fun(t)[0]<a:lo=t
            else:hi=t
        t=lo
        if fun(t)[1]>b:low=l
        else:high=l
        if high-low<10:break
    for pad in (512,8192,131072):
        out=cert(l,t,pad)
        if out:return out
    raise ValueError((p,r,m,l,t))

def main():
    ans=[]
    for p,r,m in cases():
        ans.append([p,r,m,*build(p,r,m)])
        if len(ans)%500==0: print('generated',p,r,len(ans),flush=True)
    with open('join_ramps.json','w',encoding='ascii') as out:
        out.write('[\n'+',\n'.join(json.dumps(row,separators=(',',':')) for row in ans)+'\n]\n')
    print('finished',len(ans))
if __name__=='__main__':
    main()
