#!/usr/bin/env python3
"""Integer budgets and small finite checks for the fixed-class research draft.

Run with ordinary Python 3.10+ and no extra packages.  No verification here
can certify an asymptotic estimate, the cited preprints, or a priority claim.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, lcm, prod
from random import Random

def require(test, msg):
    if not test:
        raise ArithmeticError(msg)

def ceilq(a, b):
    return (a+b-1)//b

def budgets():
    print("POWERS | exact rational arithmetic throughout")
    w=F
    hv=F(8,10**6)
    alpha=F(95,10**6)
    err=[alpha-9*hv,alpha-8*hv,F(1,2560)-2*alpha-16*hv]
    require(2*alpha<F(1,100) and F(4,5)+6*hv<1,"tiling and frequency range")
    require(min(err)>F(2,10**5), "content and boundary errors")
    print("column | least boundary or nonzero-mode saving =",min(err))
    sigma,u=F(136,10**6),F(242,10**5)
    require(4*sigma<F(1,1000) and 15*F(1,1000)<F(3,10),"graph density and diagonal")
    require((6+7*3)*F(1,1000)<F(1,2),"quadratic recurrence")
    require(66*sigma<4*u,"nonconcentration")
    print("graph | 66 sigma =",66*sigma,"< 4u =",4*u)
    b0=F(1,100)
    Z=F(162,10**5)
    c2=F(248,10**5)
    c3=F(165,10**7)
    c=F(16,10**6)
    T0=3*b0/2
    require(b0/4>c2>u and (c2-3*Z/2)==F(5,10**5),"model range")
    require(5*b0<1 and 2*b0-3*(3*b0-T0)<-b0 and b0-T0==-b0/2,"Poisson")
    require(T0+2*b0<F(3,10)-b0 and 4*b0<1, "hybrid sieve and separation")
    require(Z<=T0 and 16*b0+T0<F(1,2), "local/real separation")
    require(F(1,24)/4==F(1,96) and F(1,2)/4==F(1,8),"local exponent")
    savings=[sigma/8,(c2-3*Z/2)/2,Z/96]
    require(min(savings)>c3>c, "U3 powering")
    print("model | available U3 savings =",[str(x) for x in savings])
    lam=c/32
    E,H,D=F(1,24),F(9,100),F(36,100)
    require(16*lam==hv and 7+H+6*E<8 and 3+H+2*E<4, "height bounds")
    size=1+2*E+2*(H+3+2*(1+2*E)+4*(1+H+2*E))
    require(size<22, "parameter triples")
    require(H>2*E and D>H and D<1, "growing progressions")
    require(22+2*E+1+max(-24,16+24-64)<-F(1,2) and (22+F(1,2))*lam<F(2,10**5), "distinct forms")
    power1=H-2*E
    power2=D-4*E-2*H
    power3=1-6*E-D-4*H
    require((power1,power2,power3)==(F(1,150),F(1,75),F(3,100)),"powers after squares")
    raw=min(power1/2,power2/4,power3/8,(1-4*E)/4)
    require(raw>F(1,1000),"raw bound")
    print(f"amplification | triple exponent {size} < 22, powers {power1}, {power2}, {power3}, final {raw}")
    # The monomials in S and T are affine on each of the triangles
    # 0<=s<=t<=E and 0<=t<=s<=E. Test all extreme points.
    for S,T in product((0,E), repeat=2):
        U=max(0,S-T)
        require(2*(T-S+U)<=2*E and 2*T+U<=2*E, "first-square ratios")
        require(4*T+3*U-2*S<=4*E and 4*(T-S+U)<=4*E,"second-square ratios")
        require(6*T+5*U-4*S<=6*E,"third-square ratio")
        require(D+H+T-S>0 and 2*H-S-T>0,"recurrence factors")
    norm=1+lam*E
    require((2*b0+T0)*norm<w('.0351') and norm*(1+3*b0)<w('1.04'),"model phases")
    require(b0*norm<w('.01001') and (1+2*b0)*norm+w('.0001')<w('1.0202'),"lengths")
    big,twolengths=w('1.0202'),w('2.0101')
    require((2+b0)*norm<twolengths, "ambient areas")
    bc=norm+max(twolengths*F(7,20)+big/4,twolengths*F(3,8)+big/8)
    require(bc<w('1.9587') and w('1.9587')+w('.01001')/2<w('1.964'), "BC estimate")
    require(w('1.964')+w('.0351')<2 and w('.00005')>0,"phase sum")
    print(f"rational phases | BC exponent < 1.9587, total at most {w('1.964')+w('.0351')}")
    eta,theta,delta=F(1,10**8),F(101,10**10),F(102,10**10)
    require(eta<theta<delta<lam/48==F(1,96000000),"prime range")
    require((F(1,2)+delta)*F(3,10)<F(16,100),"convolution scale")
    require(F(3,10**6)-F(8,1000)+2*theta<0,"three intervals")
    require(F(16,100)<F(101,630)-F(1,10000) and F(1,2)+theta<F(53,105)-F(1,10000),"FR margins")
    e=(delta-theta)/1000
    require(F(565,1000)<F(4,7)-e and F(1,2)+theta<F(127,224)-10*e,"Maynard 8.6")
    require(F(68,100)<F(153,224)-10*e and F(177,100)<F(57,32)-10*e,"Maynard 8.3")
    print(f"endpoints | eta={eta} < theta={theta} < delta={delta} < lambda/48={lam/48}")
    print(f"proposed level = {F(1,2)+eta}")
    # Original Pei input, independently of the mixed-cube bound.
    P=8192
    D=H=0
    bits=[]
    for k in range(1,7):
        rho=((2*P+3)*3**(6-k)-3)//2
        S=k*(k+1)//2
        n=k*(S+2)
        J=S*(2*k-1)**2
        G=prod(2+comb(l,k-1) for l in range(k,n))
        L=1+2**(k-1)*G*(6*rho+3*D+8)
        w=100*k*(S+1)*(k+J)*L
        bits.append(w.bit_length())
        H=max(H,w)
        D=2+k*J*L
    require(bits==[36,67,205,680,1968,4890] and D.bit_length()==4879,"integer recursion")
    A=max(H,3*D+2*P+5)
    require(A<2**4890 and 26+11+4890+56==4983<5000, "appendix")
    require(F(2,10**8)>F(1,2**26) and 400*F(1,2**27)<F(1,2), "appendix transfer")
    print(f"short deduction | original H bit lengths {bits}, A1 bit length {A.bit_length()}")


def hecke_checks():
    """Rational SL2 transforms encoded entirely as integer matrices A=P*g."""
    from collections import defaultdict
    print("CHANGES OF BASIS | complements, CRT, line coordinates and directions")
    def act(A,v):
        return (A[0]*v[0]+A[1]*v[1], A[2]*v[0]+A[3]*v[1])
    def det(u,v):
        return u[0]*v[1]-u[1]*v[0]
    def adj(A):
        return (A[3],-A[1],-A[2],A[0])
    def add(u,v,a=1,b=1):
        return tuple(a*x+b*y for x,y in zip(u,v))
    def mod(v,p):
        return tuple(x%p for x in v)
    def divide(v,q):
        require(all(x%q==0 for x in v), "divisibility of vector")
        return tuple(x//q for x in v)
    def bezout(a,b):
        if b==0: return (1 if a>0 else -1),0
        r,s=bezout(b,a%b)
        return s,r-(a//b)*s
    def line(v,p):
        x,y=mod(v,p)
        require(x or y,"nonzero vector")
        return y*pow(x,-1,p)%p if x else p
    def ker(A,p):
        x,y=A[:2] if any(mod(A[:2],p)) else A[2:]
        return line((-y,x),p)
    def basis(j,p):
        return ((1,j),(0,1)) if j!=p else ((0,1),(-1,0))
    rng=Random(20261227)
    for P in [5,7,11,13,17]:
        # Enumerate the inversion-stable subfamily with entry bound 2P.
        tables=defaultdict(lambda:defaultdict(list))
        fam=set()
        for a,b,c in product(range(-2*P,2*P+1), repeat=3):
            r=P**2+b*c
            if a:
                if r%a or abs(r//a)>2*P: continue
                ds=(r//a,)
            elif r: continue
            else: ds=range(-2*P,2*P+1)
            for d in ds:
                A=a,b,c,d
                if not any(mod(A,P)): continue
                j=ker(A,P)
                e,f=basis(j,P)
                ge=divide(act(A,e),P)
                B=act(A,f)
                require(det(ge,B)==P and ker(adj(A),P)==line(B,P),"image line")
                i=0 if B[0]%P else 1
                r=ge[i]*pow(B[i],-1,P)%P
                require(mod(add(ge,B,1,-r),P)==(0,0),"r coordinate")
                tables[j][r].append(A)
                fam.add(A)
        require(all(adj(A) in fam for A in fam),"stable under inverse")
        require(len(tables)==P+1,"all input lines represented")
        passed=crt=steps=0
        for j,tab in tables.items():
            e,f=basis(j,P)
            def X(v,r):
                return (divide((det(e,v),),P)[0]+r*det(v,f))%P
            for r,As in tab.items():
                A=As[0]
                for s,Ds in tab.items():
                    C=Ds[-1]
                    # Equality of the two lattices iff g' * inverse(g) is integral.
                    c0=act(C,(A[3],-A[2]))
                    c1=act(C,(-A[1],A[0]))
                    require((r==s)==(not any(mod(c0+c1,P**2))),"lattice criterion")
            rows=[(1,0),(0,1),(1,1),(1,-1)]
            for _ in range(200):
                if len(tab)<2: continue
                r,s=rng.sample(sorted(tab),2)
                A,C=rng.choice(tab[r]),rng.choice(tab[s])
                t,u=rng.randint(-22,22),rng.randint(-9,9)
                if gcd(t,P*u)!=1: continue
                v=add(e,f,t,P*u)
                D=rng.choice([-3,-2,-1,1,2,3])
                m=rng.choice([q for q in range(1,11) if q%P])
                x,y=X(v,r),X(v,s)
                if not x or not y: continue
                a0,b0=bezout(*v)
                w=(-b0*D,a0*D)
                require(det(v,w)==D,"complement")
                zs=[]
                for G,h,l,Z in [(A,r,s,x),(C,s,r,y)]:
                    gv=divide(act(G,v),P)
                    require(gcd(*gv)==1,"primitivity")
                    require(mod(add(gv,act(G,f),1,-Z),P)==(0,0),"X image")
                    z=(-D*pow(t*Z,-1,P))%P
                    zs.append(z)
                    w0=divide(add(act(G,w),gv,1,z),P)
                    require(det(gv,w0)==D,"sheared complement")
                    b=mod(add(w0,gv,1,rng.randrange(m)),m)
                    js=[i for i in range(m) if mod(add(act(G,w),gv,1,i),m)
                        ==mod(add(b,b,P,0),m)]
                    require(len(js)==1, "unique residue for correction")
                    j0=js[0]
                    n=(m*pow(m,-1,P)*z+P*pow(P,-1,m)*j0)%(m*P)
                    corrected=divide(add(act(G,w),gv,1,n),P)
                    require(mod(corrected,m)==b and det(gv,corrected)==D,"CRT correction")
                    crt+=1
                    if all(sum(a*b for a,b in zip(row,act(G,f)))%P for row in rows):
                        for a,b1 in rows:
                            step=act(adj(G),(-m*b1,m*a))
                            require(X(step,h)==0 and X(step,l)!=0,"independent local steps")
                            require(act(G,step)==(-m*P**2*b1,m*P**2*a),"form invariance")
                            steps+=1
                require(((zs[0]-zs[1])*x*y-D*(r-s))%P==0,"phase difference")
                passed+=1
        require(passed>0 and steps>0,"sample coverage")
        print(f"P={P:2}  matrices={len(fam)}  pairs={passed}  CRT={crt}  directions={steps}")


def phase_checks():
    """Exact counts of the coefficients of a primitive-root sum.
    Enumerate four-step sums first, then combine two independent copies.
    """
    from collections import Counter
    print("LOCAL PHASE | eight differences with poles set to zero")
    for p in [7,11,13,17,19]:
        inv=[0]+[pow(x,-1,p) for x in range(1,p)]
        # For each starting point apply four unnormalized signed differences.
        # If a pole occurs the whole term is omitted.
        counts=Counter()
        for a,b,c,d in product(range(p),repeat=4):
            t=(1,1+a,1+b,1+c,1+d,1+a+b,1+a+c,1+a+d,1+b+c,1+b+d,
               1+c+d,1+a+b+c,1+a+b+d,1+a+c+d,1+b+c+d,1+a+b+c+d)
            if any(n%p==0 for n in t): continue
            s=[inv[n%p] for n in t]
            h=(s[0]-sum(s[1:5])+sum(s[5:11])-sum(s[11:15])+s[15])%p
            if a==b==c==d==1: require(5*h%p==1, "nonzero numerator")
            counts[h]+=1
        require(counts[0]<=15*p**3, "polynomial bound")
        single=Counter()
        for x,h in product(range(1,p),counts):
            single[inv[x]*h%p]+=counts[h]
        phases=Counter()
        for h,k in product(single,repeat=2): phases[h*k%p]+=single[h]*single[k]
        require(len({phases[i] for i in range(1,p)})==1,"all nonzero parameters equal")
        value=F(phases[0]-phases[1],p**10)
        valid=sum(counts.values())
        predicted=F((p-1)**2*(valid**2-(valid-counts[0])**2)
                    -(p-1)*(valid-counts[0])**2,p**10)
        require(value==predicted and 0<=value<=F(31,p),"complete phase")
        print(f"P={p:2}  admissible={valid}/{p**4}  zeros={counts[0]}  complete box={value}")


def fourier_checks():
    """Exact sums in Z[z]/(1+z+...+z^(p-1)). No floating-point Fourier tests.
    Transforms and averaging sums are unnormalized and powers of p are
    restored explicitly in each comparison.
    """
    from collections import Counter
    print("FOURIER | direct sums versus the mixed cube, both Cauchy steps and shift measures")
    rng=Random(1051739)
    for p in [5,7,11,13]:
        def atom(i):
            return Counter({i%p:1})
        def total(seq):
            out=Counter()
            for a in seq: out.update(a)
            return out
        def mult(*args):
            v=atom(0)
            for a in args:
                u=Counter()
                for i,c in v.items():
                    for j,d in a.items():
                        u[(i+j)%p]+=c*d
                v=u
            return v
        def conj(a):
            return Counter({(-i)%p:c for i,c in a.items()})
        def times(n,a):
            return Counter({i:n*c for i,c in a.items()})
        def eq(a,b,msg):
            require(len({a[i]-b[i] for i in range(p)})==1,msg)
        def ft(A,l):
            return total(mult(A[x],atom(-l*x)) for x in range(p))
        ids=range(p)
        F=[atom(rng.randrange(p)) if rng.randrange(8) else Counter() for _ in ids]
        mset=range(1,4)
        nset=range(1,5)
        a={m:atom(rng.randrange(p)) for m in mset}
        b={n:atom(rng.randrange(p)) for n in nset}
        C=[total(mult(a[m],b[n]) for m in mset for n in nset if m*n%p==x) for x in ids]
        def cube():
            for h in ids:
                for x,u,v in product(ids,repeat=3):
                    pos=[x,(x+u)%p,(x+v)%p,(x+u+v)%p]
                    if not C[x]: continue
                    yield mult(C[x],conj(F[pos[1]]),conj(F[pos[2]]),F[pos[3]],
                               conj(F[(x+h)%p]),F[(x+u+h)%p],F[(x+v+h)%p],conj(F[(x+u+v+h)%p]))
        direct=total(cube())
        transformed=Counter()
        autocorr=[Counter() for t in ids]
        FF=[ft(F,l) for l in ids]
        for h in ids:
            A=[mult(C[x],conj(F[(x+h)%p])) for x in ids]
            B=[mult(F[x],conj(F[(x+h)%p])) for x in ids]
            for l in ids:
                aa,bb=ft(A,l),ft(B,l)
                transformed.update(mult(aa,conj(bb),bb,conj(bb)))
                autocorr[l].update(mult(bb,conj(bb)))
        eq(times(p,direct),transformed, "mixed cube")
        for l in ids:
            v=total(mult(FF[i],conj(FF[i]),FF[(i-l)%p],conj(FF[(i-l)%p])) for i in ids)
            eq(times(p,autocorr[l]),v,"frequency second moment")
        selected={h:rng.randrange(p) for h in ids if h%3!=1}
        shifts=0
        for m,k in product(mset,range(-3,4)):
            z=m*k
            ns=[n for n in nset if n+k in nset]
            T=[mult(conj(F[(x+z)%p]),F[x]) for x in ids]
            chi=[atom(z*selected[h]) if h in selected else Counter() for h in ids]
            bw={n:mult(b[n+k],conj(b[n])) for n in ns}
            direct=total(mult(T[(h+m*n)%p],conj(chi[h]),bw[n]) for n,h in product(ns,ids))
            ftchi=[ft(chi,l) for l in ids]
            W=[total(mult(bw[n],atom(m*n*l)) for n in ns) for l in ids]
            four=total(mult(ft(T,l),conj(ftchi[l]),W[l]) for l in ids)
            eq(times(p,direct),four,"shifted correlation")
            left=total(mult(ftchi[l],conj(ftchi[l]),W[l],conj(W[l])) for l in ids)
            right=Counter()
            for v in range(-3,4):
                weight=total(mult(bw[n+v],conj(bw[n])) for n in ns if n+v in bw)
                g=total(atom(z*(selected[(h+m*v)%p]-selected[h]))
                        for h in selected if (h+m*v)%p in selected)
                four=total(mult(ftchi[l],conj(ftchi[l]),atom(m*v*l)) for l in ids)
                eq(times(p,g),four,"edge sign")
                right.update(mult(weight,g))
                shifts+=1
            eq(left,times(p,right),"weighted window")
        print(f"p={p} cube and point masses agree, {shifts} signed edge identities")


def recovery_checks():
    """Reconstruct individual surviving terms and check the determinant,
    both lifting equivalences, and the two integral numerator rows."""
    print("AMPLIFICATION | complete finite counts with signed numerators")
    from collections import defaultdict
    ok=negative=shared=extra=0
    primes=(3,5,7,11,13)
    for a in (-7,-2,1,3,4):
        for s,t,g,l in product(range(3,13),range(3,13),range(1,4),primes):
            if gcd(s,t)!=1 or gcd(a,g*s*t)>1 or gcd(g*s*t,l)>1:continue
            u=a*pow(s,-1,t)%t or t
            v=(s*u-a)//t
            rows=[]
            mult=defaultdict(set)
            for p,n in product(primes,range(3,26)):
                if p==l or gcd(p,g*s*t)>1 or gcd(n,g*s*t*p*l)>1:continue
                if (s*p-t*l)%n:continue
                r=(s*p-t*l)//n
                if not r:continue
                require(gcd(r*n,s*t*p*l)==1,"retained coprimality")
                m0=a*pow(n,-1,g*s)%(g*s)
                m20=a*pow(n,-1,g*t)%(g*t)
                for m,m2 in product((m0+g*s,m0+2*g*s),(m20+g*t,m20+2*g*t)):
                    j,k=(l*m-r*v)//s,(p*m2-r*u)//t
                    require(j*s+r*v==l*m and k*t+r*u==p*m2,"integral recovery")
                    require((v*p-u*l+j*n)%(g*l)==(v*p-u*l+k*n)%(g*p)==0,"lifts")
                    b=j*t+r*u
                    require(s*b==t*l*m+a*r and s*(p*m-b)==r*(m*n-a), "identities")
                    rows.append((p,r,j,k,n,m,m2,b))
            for z,Z in product(rows,repeat=2):
                p,r,j,k,n,m,m2,b=z
                P,R,J,K,N,M,M2,B=Z
                d=(j*R-J*r)//l
                require(d*l==j*R-J*r and d*s==R*m-r*M,"minor")
                if d==0 or r*K==R*k: continue
                require(m*B-M*b==a*d,"determinant")
                require(d*v==j*M-J*m and l*d*t==R*b-r*B and l*d*u==j*B-J*b,"transpose lifts")
                A,C=k*R-r*J,r*(j-k)
                A1,C1=(K-J)*R,j*R-K*r
                require(A*b+C*B==p*l*d*m2 and A1*b+C1*B==P*l*d*M2,"linear forms")
                require(A*C1-A1*C==l*d*(k*R-K*r),"distinct directions")
                require(C*R+A*r!=0 and k*(C*R+A*r)==r*(A*j+C*J),"fixed direction")
                require(gcd(m,b)<=abs(a)*gcd(m,r),"gcd bound")
                mult[(z,P,R,J,N,M,B)].add(K)
                ok+=1
                negative+=(d<0)
                shared+=(gcd(g,s*t)>1)
            for z in mult.values():
                if len(z)>1: extra+=1
    require(ok and negative and shared and extra,"coverage")
    print(f"surviving pairs={ok}, negative minors={negative}, gcd(g,st)>1={shared}, free k' examples={extra}")

def local_checks():
    """Enumerate the quadratic root classes that survive averaging.
    Check all pairs of nonzero Boolean vectors admit a unit minor."""
    print("LOCAL CHARACTER INPUT | roots at prime powers and Boolean minors")
    from collections import defaultdict
    cases=0
    for l in [2,3,5,7,11]:
        for k in range(1,6):
            m=l**k
            if m>150:break
            # The monic polynomials x^2+bx+c with arbitrary b,c.
            for b in range(m):
                cl=defaultdict(set)
                for x in range(m):
                    cl[(-x*(x+b))%m].add(x%(l**ceilq(k,2)))
                require(all(len(v)<=2 for v in cl.values()),"root classes")
                cases+=m
            for h in range(m):
                rows=defaultdict(int)
                for x in range(m):
                    if gcd(x*(x+h),l)>1:continue
                    xi=-h*pow(x*(x+h),-1,m)%m
                    rows[xi]+=1
                require(max(rows.values(),default=0)**2<=4*gcd(h,m)*m,"stationary proportion")
    v=list(product((0,1),repeat=3))[1:]
    for a,b in combinations(v,2):
        require(any(abs(a[i]*b[j]-a[j]*b[i])==1 for i,j in combinations(range(3),2)),"unit minor")
    print(f"monic quadratics checked={cases}, all 21 pairwise minors admit a unit")

def graph_checks():
    """Exact affine identities and the no-wrap calculation using a family
    of concrete complete bipartite examples with nonzero additive noise."""
    print("GRAPH | common affine label calculation over exact rationals")
    def centre(x):
        return x-(x+F(1,2))//1
    tests=0
    rng=Random(5107)
    for M in (81,149,250):
        N=M+23
        for m0 in [2,3,5,7]:
            # r and s are in a fixed class modulo m0, so the unperturbed
            # labels (one of m0 rational values) give integral edge products.
            offset=F(171,257)
            labels={i:offset+F(rng.randrange(m0),m0)+F(rng.randrange(-5,6),100*M*N)
                    for i in range(1,4*M,m0)}
            r0,r1=1,1+m0
            r2=1+m0*(M//m0)
            t,l=r1-r0,r2-r0
            def P(r,s):
                return (s-r0)*labels[r0]-(s-r)*labels[r]
            values=[]
            for s in [a for a in labels if 2*M<a<3*M]:
                for r in (r0,r1,r2):
                    require(abs(centre((s-r)*(labels[s]-labels[r])))<=F(1,N),"window")
                a,b=P(r1,s),P(r2,s)
                e1,e2=centre(t*labels[s]-a),centre(l*labels[s]-b)
                c=centre(l*a-t*b)
                require(c==t*e2-l*e1,"compatibility of signs")
                fine=centre(t*labels[s]-(a-c/l))
                require(fine==t*e2/l,"precision improvement")
                values.append(c)
                tests+=1
            require(all(a-2*b+c==0 for a,b,c in zip(values,values[1:],values[2:])),"affine lifts")
    print(f"checked {tests} simultaneous label lifts")



def sparse_checks():
    """Split the modulus at primes of k, including higher powers of them."""
    print("RATIONAL PHASE | progression, CRT, support and harmonic denominator")
    rng=Random(764273)
    tests=high=zero=0
    for q in range(2,321):
        tmp=q
        f=1
        for d in range(2,q+1):
            if tmp==1:break
            if tmp%d:continue
            w=1
            while tmp%d==0:
                w*=d; tmp//=d
            if w>d:f*=w
        for k in range(1,61):
            h=rng.randrange(0,k)
            while gcd(h,k)>1:h=rng.randrange(0,k)
            j=q
            while gcd(k,j)>1:j//=gcd(k,j)
            z=q//j
            g=gcd(k,z)
            require(gcd(z,j)==1 and gcd(k,j)==1 and (f*k)%z==0,"powerful extraction")
            high+=int(z>k)
            a=rng.choice([-7,-1,1,7])
            if gcd(q,a)>1:a=1
            n=rng.randrange(1,3*q)
            while gcd(n,q)>1:n=rng.randrange(1,3*q)
            for iv in [0,rng.randrange(q),h*q//k]:
                L=k*iv-h*q
                L-=(2*L+k*q-1)//(2*k*q)*(k*q)
                i=(L+h*q)//k
                require(-k*q<2*L<=k*q and i%q==iv and L%g==0,"centred frequency")
                require((j-(-L//g)*pow(h*z//g,-1,k//g))%(k//g)==0,"one class")
                left=a*i*pow(n,-1,q)
                right=a*i*pow(j*n,-1,z)*j+a*L*pow(z*k*n,-1,j)*z
                require((left-right)%q==0,"phase split")
                if L==0:
                    zero+=1
                    require(q%k==0 and i==h*q//k,"zero term")
                tests+=1
    print(f"checked {tests} phases including {zero} zero modes and {high} pairs with z>k")


def two_u_checks():
    """Eighth powers remove radicals.  Use Gaussian units on small fields."""
    print("TWO U3 NORMS | complete sums over four independent directions")
    rng=Random(23145)
    count=0
    # Integers e mod 4 encode i^e, so all real and imaginary parts are exact.
    for p in [3,5,7,11,13]:
        for i in range(32):
            a=rng.randrange(2,p)
            f=[[rng.randrange(4) for x in range(p)] for j in range(4)]
            def power(f):
                total=0
                for h in range(p):
                    v=[(f[(x+h)%p]-f[x])%4 for x in range(p)]
                    for k in range(p):
                        w=[0]*4
                        for x in range(p):w[(v[(x+k)%p]-v[x])%4]+=1
                        total+=(w[0]-w[2])**2+(w[1]-w[3])**2
                return F(total,p**4)
            row=[0]*4
            for x in range(p):
                for y in range(p):
                    row[(f[0][x]+f[1][y]+f[2][(x+y)%p]+f[3][(x+a*y)%p])%4]+=1
            lhs=F((row[0]-row[2])**2+(row[1]-row[3])**2,p**4)**4
            require(lhs<=power(f[0])*power(f[1]),"two U3 norms")
            count+=1
    print("checked",count,"weighted complete sums without floating point")

def lcm_checks():
    """Prime powers assigned to cube vertices; also test the local weight inequality."""
    print("LOCAL MASS | CRT on assigned prime powers and LCM divisibility")
    rows=list(product((0,1),repeat=3))[1:]
    rng=Random(65539)
    tests=0
    for parts in [(2,3),(3,4),(5,2),(7,3)]:
        e=prod(parts)
        for i,j in product(range(7),repeat=2):
            x=rng.randrange(0,e)
            a,b=rows[i],rows[j]
            total=sum((x+a[0]*h+a[1]*k+a[2]*l)%parts[0]==0 and
                      (x+b[0]*h+b[1]*k+b[2]*l)%parts[1]==0
                      for h,k,l in product(range(e),repeat=3))
            require(total==e**2,"conditional probability 1/e")
            tests+=1
    for it in range(1600):
        ls=[rng.randint(1,40) for _ in range(8)]
        ds=[rng.randint(1,50) for _ in range(8)]
        J=lcm(*ls)
        for j,d in enumerate(ds):
            require((prod(ls)*prod(ds)//J)%d==0,"lifted conductor period")
            other=lcm(*(ls[:j]+ls[j+1:]))
            g=gcd(d,J//ls[j])
            require(other%(J//ls[j])==0 and gcd(other,d)%g==0,"LCM allocation")
            # 96th powers in min(1,g^(1/2) d^(-1/24)) <= g^(1/8) d^(-1/96).
            require(min(d**4,g**48)<=g**12*d**3,"local interpolation")
    print(f"checked {tests} conditional counts and {1600*8} LCM weights")

def congruence_checks():
    """Rational part of the quadratic, including q and Q sharing prime factors."""
    print("LABELS | quadratic classes at the common denominator")
    rng=Random(11421)
    tests=shared=0
    for Q in range(1,200):
        m=Q
        omega=0
        for d in range(2,Q+1):
            if m%d==0:
                omega+=1
                while m%d==0:m//=d
        for q in range(1,21):
            a=rng.randrange(1,Q+1)
            while gcd(a,Q)>1:a=rng.randrange(1,Q+1)
            b=rng.randrange(1,q+1)
            while gcd(b,q)>1:b=rng.randrange(1,q+1)
            s0=rng.randrange(q*Q)
            D=0
            for n in range(Q):
                s=s0+n*q
                P=(a*q*q*n*n+(2*a*q*s0+b)*n)%Q==0
                R=(a*q*(s*s-s0*s0)+b*(s-s0))%(q*Q)==0
                require(P==R,"rational quadratic lifting")
                D+=P
            require(D*D<=4**omega*Q,"root count")
            tests+=1
            shared+=int(gcd(q,Q)>1)
    print(f"checked {tests} quadratics, {shared} with gcd(q,Q)>1")



def entropy_budget():
    print("APPENDIX B | dimension and power sum bounds")
    glue=[]
    for j in range(1,6):
        ell=2**j
        t=comb(2**ell,2)
        require(t+1<=2**(63 if j==5 else 31),"original dimension")
        s1=t*(t+1)//2
        s2=t*(t+1)*(2*t+1)//6
        s3=s1*s1
        initial=10+7*63+6*t+(7+5*63)*t+s1
        a=initial+ceilq(4*s3,5)+s2+193*s1
        if j==5:
            require(5*a<=4*2**250+5*2**195, "gluing upper bound")
        else:
            require(a<=2**125, "smaller j")
        glue.append(a)
    total=157+sum((5-i)*n for i,n in enumerate(glue))
    require(total<2**250, "appendix B exponent")
    print(f"gluing | log2(1 / eta_out) <= {total} < 2**250")
    for k in range(1,16):
        n=k*(k*(k+1)//2+2)
        A=prod(2+F(l,l-k+1) for l in range(k,n))
        require(A<=3**(n-k)*comb(n-1,k-1),"product of gluing exponents")

def glue_checks():
    """Check gluing as an equivalence and projections by counting finite sets."""
    print("GLUING | partial maps on cyclic groups, all increments including zero")
    cases=matches=0
    for M,p,k,l in [(3,3,1,2),(4,2,2,2),(3,3,2,3),(3,2,3,3)]:
        subsets=list(combinations(range(l),k-1))
        subsets_low=list(combinations(range(l),k))
        projections=[[i for i,S in enumerate(subsets) if a not in S] for a in range(l)]
        require(all(sum(i in pr for pr in projections)==l-k+1
                    for i in range(len(subsets))),"multiplicity in projections")
        def signed(indices):
            for signs in product((0,1), repeat=len(indices)):
                yield sum((1<<idx)*s for idx,s in zip(indices,signs)), (-1)**sum(signs)
        forms={S:list(signed(S)) for S in subsets+subsets_low}
        def diff(values,S,base=0):
            return sum(sgn*values[mask|base] for mask,sgn in forms[S])%p
        high=list(combinations(range(l+1),k))
        for S in high:
            forms[S]=list(signed(S))
        def good(vals,dim,F):
            if -1 in vals: return False
            for S in F:
                mask=sum(1<<i for i in S)
                for j in range(1<<dim):
                    if not (mask&j) and diff(vals,S,j): return False
            return True
        for f in product(range(-1,p),repeat=M):
            for h in product(range(M),repeat=l):
                off=[sum(h[j] for j in range(l) if mask&(1<<j)) for mask in range(1<<l)]
                rows=[[f[(m+t)%M] for t in off] for m in range(M)]
                top=[tuple(diff(v,S) for S in subsets) if good(v,l,subsets_low)
                     else None for v in rows]
                T={val for val in top if val is not None}
                upper=prod(len({tuple(t[i] for i in pr) for t in T}) for pr in projections)
                require(len(T)**(l-k+1)<=upper, "projection inequality")
                for a,b in product(range(M),repeat=2):
                    same=top[a] is not None and top[a]==top[b]
                    require(same==good(rows[a]+rows[b],l+1,high),"pairing bases")
                    cases+=1
                    matches+=same
    print(f"checked {cases} base pairs, {matches} admissible glued cubes")



if __name__=="__main__":
    budgets()
    hecke_checks()
    phase_checks()
    graph_checks()
    fourier_checks()
    local_checks()
    recovery_checks()
    sparse_checks()
    two_u_checks()
    lcm_checks()
    congruence_checks()
    entropy_budget()
    glue_checks()
    print("PASS | finite identities and power checks, not an asymptotic proof")
