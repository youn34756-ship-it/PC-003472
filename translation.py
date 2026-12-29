"""Independent symbolic translation checks, 2012.00381 bases and potentials with 2008.12761 (98),(100),(106)."""
from sympy import symbols, eye, diag, Matrix, cancel, pi, sqrt, simplify
n,x,y,a,e,u,f,L,s=symbols('n x y a e u f L s')
h=1-a*x-e*y
T,U,R,V,W=e-u,-e*x-f,a-n*u,a*y-n*(L+n*f),f+x*u
C=diag(-1,1,-1)
LH=Matrix([[-a,-e,1],[1,0,0],[0,1,0]])
LD=Matrix([[1,0,0],[0,1,0],[0,-n,1]])
LR=Matrix([[1,0,0],[0,0,1],[0,1,0]])
def X(basis,p,q,end):
    return basis*Matrix([[-1,0,p],[0,-1,q],[0,0,s-end]])*basis.inv()
def check(name,difference):
    for value in difference:
        assert cancel(value)==0, (name, value)
    print(name,'OK')
assert simplify((8/(3*pi))*sqrt(8/(3*pi))*sqrt(27*pi/32)-4/pi)==0
XL=X(eye(3),T,U,-h)
XR=X(LR,-R,V,L)
H0,H1=X(LH,0,0,-h),X(LH,x,y,0)
D0,D1=X(LD,0,0,0),X(LD,u,f,L)
A=Matrix([[1,0,0],[x,1,W],[0,0,1]])
BH=H0*H1.inv()
BD=D0*D1.inv()
check('left',-(s+h)*A*XL.inv()-Matrix([[s+h,0,-T],[x*(s+h),s+h,-(x*T+U+W)],[0,0,-1]]))
check('hor',s*BH-Matrix([[s+1,a,e],[-x,s-x*a,-x*e],[-y,-y*a,s-y*e]]))
check('disk',(s-L)*BD-Matrix([[s-L,-u*n,-u],[0,s-L-f*n,-f],[0,(L+n*f)*n,s+n*f]]))
check('right',XR*C*A.T-Matrix([[1,x-R,0],[0,s-L,0],[0,V+W,1]]))
v=Matrix([[1,a,e]])
Q=n*x+y
S=h+L
p=Matrix([1,-x,-y])
BHi=eye(3)-p*v/(s+h)
BDi=eye(3)+Matrix([u,f,-L-n*f])*Matrix([[0,n,1]])/s
check('inverse H',BHi*BH-eye(3))
check('inverse D',BDi*BD-eye(3))
q=(s+n*f)*(s+h)+a*(s*x+f*Q)
check('right entry',[(-XR.inv()*BDi*BHi*XL*C)[1,1]*s*(s+h)*(s-L)-q])
check('adapted covector',v*H1.inv()*s-v)
v1=h*x-f*Q
vb=Matrix([-S*(h+u*Q)-R*v1,v1,S*(h*y+(L+n*f)*Q)+V*v1])
corr=-u-a*f+e*(L+n*f)
Z=Matrix([[S,-S*(-R-a*S+e*V)+corr*(-n*S+V),S*e-corr]])
check('horizon row',(v*XL*C).subs(s,-h)-Matrix([[1,-a,-T-a*U]]))
check('horizon column',h*S*(XR.inv()*BDi*p).subs(s,-h)-vb)
check('projection',-S*(v*BD*XR).subs(s,-h)-Z)
check('contraction',[ (Z*vb)[0]+h*h*S*S ])
