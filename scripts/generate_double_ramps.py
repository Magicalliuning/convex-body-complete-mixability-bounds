"""Generate integer enclosures of the clipped ramp split. Run on one CPU."""
if not __debug__:
    raise RuntimeError("do not use -O")
import json

N = 10**15
def build(p, m):
    n=2*m+1
    D=(p+2)*(p+3)*N**(p+3)
    C=D*2*n*(p+2)
    w=C*m//n
    a1=D*(2*n-p-2)
    # m*a = n/(p+2) - 1/2
    def fun(j):
        if j<=0:
            return -j*w,-j*a1,-w,-a1
        if j>=N:
            F=C
            G=2*C//(p+2)
            H=6*C//((p+2)*(p+3))
        else:
            u=(N-j)**p
            v=N+p*j
            vv=2*N*v+p*(p+1)*j*j
            vvv=3*N*vv+p*(p+1)*(p+2)*j**3
            F=C-2*n*(p+2)*(p+2)*(p+3)*N**2*v*u
            G=2*C//(p+2)-2*n*(p+2)*(p+3)*N*vv*u
            H=6*C//((p+2)*(p+3))-2*n*(p+2)*vvv*u
        return j*(F-w)-N*G,j*(G-a1)-N*H,F-w,G-a1
    l=(4*N*(p+1)//(2*m)-3*N)//p
    t=(8*N-6*N*(p+1)//(2*m))//p
    for _ in range(28):
        a,b,e,g=fun(l)
        c,d,f,h=fun(t)
        det=e*h-f*g
        if det==0:break
        dl=((f*(b-d)-h*(a-c))//det)
        dt=((e*(b-d)-g*(a-c))//det)
        if l+dl>=t+dt or l+dl<-3*N or t+dt>4*N: break
        l+=dl
        t+=dt
        if abs(dl)+abs(dt)<=2:break
    def cert(l,t,pad):
        L=l-pad; U=l+pad
        R=t-8*pad; V=t+8*pad
        if L>=U or R<=U or V<=R:return False
        fL=fun(L); fU=fun(U); fR=fun(R); fV=fun(V)
        if not(fU[2]<0 and fR[2]>0 and fR[0]<fU[0] and fV[0]>fL[0]):return False
        def root(j,plus):
            fj=fun(j)
            s=R
            y=V
            while y>s+1:
                z=(s+y)//2
                if fun(z)[0]<fj[0]:s=z
                else:y=z
            return s,y,fun(s)[1]>fj[1] if plus else fun(y)[1]<fj[1]
        r1,r2,ok1=root(L,True)
        r3,r4,ok2=root(U,False)
        if ok1 and ok2:
            return [L,U,r1,r2,r3,r4]
    for pad in [32,512,8192]:
        r=cert(l,t,pad)
        if r:return r
    # Guaranteed fall-back: enclose the mass root at each candidate l.
    low=-2*N; high=N//p
    for _ in range(55):
        l=(low+high)//2
        a,b,_,_=fun(l)
        lo=N//p
        hi=4*N
        while hi>lo+1:
            t=(lo+hi)//2
            if fun(t)[0]<a:lo=t
            else:hi=t
        t=lo
        if fun(t)[1]>b:low=l
        else:high=l
        if high-low<10:break
    for pad in [128,2048,32768,524288]:
        r=cert(l,t,pad)
        if r:return r
    raise ValueError((p,m,l,t))

def main():
    ans=[]
    for p in range(3,64):
        for m in range((p+2)//2,p+2):
            if (p,m)==(3,2):continue
            ans.append([p,m,*build(p,m)])
        if p%5==0: print('generated',p,len(ans),flush=True)
    with open('double_ramps.json','w',encoding='ascii') as out:
        out.write('[\n'+',\n'.join(json.dumps(row,separators=(',',':')) for row in ans)+'\n]\n')
    print('finished',len(ans))
if __name__=='__main__':
    main()
