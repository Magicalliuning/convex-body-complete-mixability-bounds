"""Exact inequalities for the large-p case of BETA_GROUPS.md, r=3."""
if not __debug__:
    raise RuntimeError("standard Python is required")
from fractions import Fraction as Q

def require(ok,msg):
    if not ok:raise ValueError(msg)

def expm(x):
    require(0<=x<72,"Taylor range")
    term=Q(1); total=term
    for i in range(1,71):
        term*=Q(x)/i
        total+=term
    return (1/(total+term*x/71/(1-x/72)),1/total)

def main():
    m=41; J=Q(19,50)*m; L=Q(11,4)
    G=Q(7,100); H=Q(34,1000); s=Q(13,10); t=Q(19,10)
    tail=(1+J+Q(81,160)*J*J)*expm(J)[1]
    require(m*tail<Q(11,10000) and (m+1)*tail<Q(12,10000),"tail")
    require((J/s+2+s/J)/(4*m*s)<G,"first reserve")
    require((J/t+2+t/J)/(2*(2*m+1)*t)<H,"second reserve")
    knees=[Q(65,100),Q(145,100),Q(43,10),Q(59,10)]
    for j,c in enumerate([G,G+H+Q(2,1000),H]):
        for x in knees[j:j+2]:
            y=x+max(Q(0),x*x-2*x+x*x/80)/(2*(80-x))
            require(x*x*expm(y)[0]/2>c,("minimum",j))
    lo=expm(L+L*L/(2*(80-L)))[0]
    bottom=1-expm(L)[1]*(1+L+Q(81,160)*L*L)
    top=1-lo*(1+L+L*L/2)
    require(bottom>Q(515,1000) and top<Q(543,1000),"CDF")
    a=Q(195,100); tiny=Q(11,10000)
    require(Q(515,1000)+G*(a+s-L)-H*(a+t+L-Q(575,100))-tiny>Q(1,2),
            "left mass")
    D=Q(543,1000)-L**3*lo/2
    require(D<-Q(8,100),"left moment")
    require(-Q(8,100)+G*s*(2+s-L)+H*(Q(5,2)-Q(145,100))**2/2+Q(5,2)*tiny<0,
            "remaining moment")
    print("OK r=3 all p>=80: 2 reserves, 6 pointwise bounds, mass, first moment, tails")

if __name__=="__main__":
    main()
