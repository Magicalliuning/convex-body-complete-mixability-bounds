"""Finite parameter checks for the symmetric-height bipyramid construction."""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from fractions import Fraction as Q


def need(b,msg):
    if not b:
        raise ValueError(msg)


def checks(N,n):
    need(type(N) is int and type(n) is int and 6<=N<=n<2*N,"parameter domain")
    k=n-1
    exceptional=N==n==6
    tau=Q(12,25) if exceptional else Q(n,2*N)-Q(1,2**(N-1))
    w=1-tau
    p=w**(N-1)
    mass=1-n*p
    need(0<tau<1 and mass>0,"mass")
    c=min(Q(1),tau/w)
    need(c>Q(1,2) and 1/(Q(k))<tau,"central interval")
    cap=Q(3,2*k) if exceptional else (1+(2*c-1)*w)/k
    need(cap<tau,"partner support")
    if exceptional:
        slope=Q(2*k**3,9*(N-2))*((Q(1,2)-tau)*w**(N-2)/tau**2+
                                  Q(1,2)**(N-3)/(N-3))/(1-cap)**(N-3)
    else:
        slope=Q(2*k**3,9*(N-2)*(N-3))/c**2*(w/(1-cap))**(N-3)
    need(slope<1,"monotonicity")
    tail_mean=1-Q(N-1,N)*w
    first=Q(1,N)-2*p*tail_mean
    total=n*first/mass
    need(2*tau<total<n-N+1,"conditional total")
    margins=[1-slope,tau-cap,total-2*tau,n-N+1-total]
    if n%2==1:
        second_tail=p*(1-2*Q(N-1,N)*w+Q(N-1,N+1)*w*w)
        second=Q(2,N*(N+1))-(1+Q(1,k))*second_tail-Q(1,2*k)*c*c*p*Q(N-1,N+1)*w*w
        a,b=2*first/mass,3*second/mass
        v=b-a*a
        need(v>0 and n*v>b and n*v+b>a*tau,"endpoint splitting")
        margins.extend((v,n*v-b,n*v+b-a*tau))
    need(all(type(x) is Q and x>0 for x in margins),"nonexact or nonpositive")
    return tuple(margins)


if __name__=="__main__":
    count=odd=0
    smallest=None
    for N in range(6,32):
        for n in range(N,2*N):
            z=checks(N,n)
            count+=1
            odd+=n%2
            if smallest is None or z[0]<smallest[0]:
                smallest=z[0],N,n
    print("parameter pairs",count,"odd",odd,"minimum derivative margin",smallest)
    for bad in [(5,6),(8,7),(6,12),(True,6),(6,False)]:
        try:
            checks(*bad)
        except ValueError:
            continue
        raise RuntimeError("out-of-range input survived")
