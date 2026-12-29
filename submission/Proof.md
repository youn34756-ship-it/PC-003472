# A strict angular-momentum bound for an unbalanced black lens
**Theorem (PC-3472).** For the five-dimensional asymptotically flat stationary biaxisymmetric vacuum black lens of [the question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-3472), with positive ADM mass and the four rods L, H, D, R in that order, let the axis vectors be (0,1), (n,1), (1,0), where n is any nonzero integer. For the positive finite rod lengths of H and D, allowing the conical defect along D, the dimensionless momenta satisfy

    |x| + |y| < √(1+1/|n|),   (x,y) = √(27π/32) (J₁,J₂) / M^(3/2).

This proves the proposed inequality (96) of [1] in the general two-spin case. The proof uses the full symmetric system, and works for both signs of n without an orientation reduction. It makes no assertion of existence, balance or attainment in a limiting family. A collapsed horizon is a different rod diagram. We do not extend strictness to the boundary h=0.

The reduction of the spacetime to finite rod data is the published geometric input. The derivation below specifies which equations and signs are used. From those inputs [Lens.pc3472](PC3472.lean) is proved in Lean. The Einstein equations and the published reduction itself are not formalized here.

**References.** [1] J. Lucietti and F. Tomlinson, [On the nonexistence of a vacuum black lens](https://arxiv.org/pdf/2012.00381), §2.1, §§3.2–3.3 and §4. [2] J. Lucietti and F. Tomlinson, [Moduli space of stationary vacuum black holes from integrability](https://arxiv.org/pdf/2008.12761), in particular (104)–(108) for the order of the transition factors. In the literature search we also checked [PC-3471](https://github.com/OpenRSI-Foundation/physics-commons/issues/7873) on the difference between the four scalar equations and full symmetry, and [PC-8431](https://github.com/OpenRSI-Foundation/physics-commons/issues/8528) on regular horizons. Neither enters the proof.

## Reduction

Use the notation of (24)–(28) of [1], writing x,y for the two dimensionless momenta, a,e for the corresponding angular velocities, u,f for the two D potentials, h,L for the positive horizon and inner rod lengths. Choose length units so that 8M/(3π)=1 in the dimensionful metric, and translate the second endpoint to zero. Then (23) gives χᵢ(z₂)=4Jᵢ/π=jᵢ in these units. The spectral variable s, twice the translated spectral parameter, has turning points −h,0,L. Set

    T=e−u, U=−ex−f, R=a−nu, V=ay−n(L+nf), W=f+xu
    k=1−ax−nf, j=Ty, d=h+j, m=L+d, b=m−k.

Here b and k are new scalars, not the potentials or the spectral parameter in [1]. We have h=1−ax−ey. Put D₀=s(s+h), G=s−L. Use the bases of (4) in [1] and write C=diag(−1,1,−1).

**Convention at a join.** The placement of the inverse in the printed (12) of [1] differs from (106) of [2]. We fix this directly from continuity. In (97), (98), (100) of [2] the last diagonal in the adapted triangular factor at a point z is twice the spectral parameter minus twice z. It must be evaluated at the actual endpoint used, lower or upper. At a join, the two limiting fundamental solutions satisfy

    X_left M_left = X_right M_right,
    M_left = (X_left⁻¹ X_right) M_right.

This gives the transition in (104)–(106) of [2], with determinant one. Write Qᵢ for the product of transitions from rod i to the right and Q_R=I. Proposition 1 of [2], (116) and (119), gives symmetric Fᵢ=−Qᵢ(CQ_L)⁻¹Qᵢᵗ. In particular F_R=−Q_L⁻¹C and F_L=−Q_L C by symmetry. This also proves the congruence used below and fixes the order independently of the abbreviated formulas in [1].

In the standard basis the two exterior endpoint matrices are

    X_L = [−1 0 T; 0 −1 U; 0 0 s+h],   X_R = [−1 −R 0; 0 G 0; 0 V −1].

The intermediate factors in the product are

    B_H=I+(1,−x,−y)ᵗ(1,a,e)/s,
    B_D=I+(−u,−f,L+nf)ᵗ(0,n,1)/G.

These follow by multiplying the endpoint matrices along the same rod and using the Smarr identity. Each middle factor is the lower endpoint matrix on its rod times the inverse upper one. For H the adapted last covector is v=(1,a,e) and the potential change is (x,y). The vector in the numerator of the rank-one update is (h+ax+ey,−x,−y)ᵗ=(1,−x,−y)ᵗ. For D the corresponding covector is (0,n,1) and the potential change is (u,f), giving the second update above. Thus F_L=−X_L⁻¹ B_H B_D X_R C by symmetry. The determinant is −1, since the two middle determinants are (s+h)/s and s/G. Let A be the identity with its middle row replaced by (x,1,W). Then N=D₀G A F_L Aᵗ is a symmetric polynomial matrix of determinant −(D₀G)³. In zero-based indices its entries from direct multiplication are

    N00 = G(D₀+s+d),    N10=xD₀G,    N20=yG,
    N22 = −s²+(k−h)s−J,   J=y(u+f(a−ne)),
    N12 = −W D₀,    N11 = D₀[G(s+x²−1−L+k)−(V+W)W].

At each turning point N has rank at most one. Indeed the original product has at most a simple pole from a single rank-one residue there. At s=L the second column of N is (V+W) times its third column by the right factor (0,n,1) X_R C Aᵗ at L.

Here and below all endpoint evaluations of identities cleared of denominators are polynomial evaluations. Symmetry on the open spectral set extends to these evaluations. For the signs, the positive change of spectral scale preserves residue signs. The relevant left axis entry is the last diagonal of F_L. Its numerator is unchanged by A.

The negative left outer residue (19) gives N22(−h)<0. The denominator has positive derivative at −h. Consequently N00(−h)≤0 and j≥0. Hence d>0 and m>0. The two rank tests at 0 and −h now give

    dJ=Ly²,    j(hk+J)=(L+h)y²,    kdj=my².

For j>0 we have y≠0, hence k>0. If j=0 then y=J=0 and the negative residue still gives k>0. Write D=dj/m, so y²=kD, J=kLj/m. The relevant right outer entry equals (N02²−N00 N22)/(D₀ G)², since F_R=C F_L⁻¹ C and the middle column of A is unchanged. Simplification gives

    (F_R)11 = (k/m)(s+1−j)/D₀ + (b/m)(D₀+s+d)/(D₀ G).

The residue at L is positive by (19), so b>0. The residue at zero is nonnegative, and that at −h nonpositive. Indeed the matrices F along successive rods are related by congruence with the transition matrix or its inverse by (116) of [2]. At 0 transport the positive rank-one residue from the lower end of D to R across the transition at L, which is invertible there. At −h transport the negative rank-one residue from the lower end of H through the transitions at 0 and L, invertible at −h. The diagonal entry determining each sign is the one in the corresponding adapted basis in (19),(20). Equivalently at zero the numerator of (F_R)11 over D₀G is f(n+y(a−ne)), nonpositive by (27). These signs give

    E=k−d−kj+kD ≥ 0,      F=k−j−kd+kD ≥ 0.

### Endpoint inputs used by Lean

The following calculation makes explicit the correspondence between [Rod.System](Endpoint.lean) and [1]. It gives a second way to check the two weak residue signs. All variables in this paragraph are the normalized ones above. The right entry is q(s)/(D₀G), where

    q(s) = (s+nf)(s+h)+a(sx+fQ),     Q=nx+y.

Indeed F_R=−X_R⁻¹ B_D⁻¹ B_H⁻¹ X_L C. Inverting the two rank-one updates gives

    B_D⁻¹ = I+(u,f,−L−nf)ᵗ(0,n,1)/s,
    B_H⁻¹ = I−(1,−x,−y)ᵗ v/(s+h).

Equation (19) gives q(L)>0. We use (27) and the positivity of its denominator from (19), as explained just after (28) of [1]. They give a positive number δ with δf=−L²[n+y(a−ne)], hence q(0)=f[n+y(a−ne)]≤0.

For the remaining sign put S=h+L. Evaluate the following products at s=−h, using the outer matrices and the D update, all invertible there except X_L. Set

    wᵗ = v X_L C = (1,−a,−T−aU),
    v̄ = hS X_R⁻¹ B_D⁻¹ (1,−x,−y)ᵗ,     Z = −S v B_D X_R.

The residue of F_R there is v̄ wᵗ/(hS). Symmetry gives v̄₁=−a v̄₀ and v̄₂=−(T+aU)v̄₀. For the horizon compare F_H to F_R by the congruence with the product of the last two transitions, X_H(z₂)⁻¹ B_D X_R. Here X_H(z₂) means the upper endpoint matrix with the spectral parameter still free. Its inverse has left eigenvector v of eigenvalue 1/s. Therefore the residue of the adapted horizon entry in (20) equals

    (Z v̄)(Z w)/(hS)³ = −(Z w)/(hS),

since Z v̄=−h²S² by h=1−ax−ey. It follows that Z w>0. This is exactly the field named horizon of Rod.System. Multiplication of these three-component vectors gives the definitions in Endpoint.lean. In particular v̄₀<0 and q(−h)=−a v̄₁=a² v̄₀≤0. Only the necessary direction of the rod relations is used.

### Two scalar identities

At L we have N22(L)=−b L(L+h)/m, so b(V+W)=mW. Let z=W/b and t=nb. Since V=kz, substitution of the definitions gives

    t(x+zy)=(1−k)y−kzx.

Expanding the determinant of the displayed symmetric matrix, dividing by (D₀G)² and equating the linear and constant coefficients (eliminating x² from the latter) gives

    c=1−k+kz²,     x²=1−d−j+y²+bc,
    2xyz=k(d+j)−k²+(1−2k)D+k(k+1−d−j)z².

For an explicit coefficient check let X and Y be the right sides minus the left sides of the last two equations respectively. In the determinant expansion, substitute the middle diagonal cofactor N00 N22−N02 N20=−D₀G q(s). After moving the determinant to the left and dividing by (D₀G)² for s>L one gets

    0 = (s+d−k) X + b Y.

In this simplification use mq(s)−b(D₀+s+d)=kG(s+1−j). Evaluation at L+1 and L+2 gives X=Y=0 since b>0. See [Reduce.lean](Reduce.lean). All identities remain valid at zero momentum.

## The root estimate

Set P=1−d−j+D and A₀=P+m=1+L(L+h)/m>1. Direct addition gives

    (x+zy)²=c A₀,    2zy(x+zy)=c(P+k+D)−P.

Thus c≥0. When c>0, w=1/c is a root of

    H(D,w)=[P+k+D−Pw]²−4(dj+PD)(1+(k−1)w).

For j>0 we show w>max(1,k). When varying D below we always vary P=1−d−j+D with it. From E≥0 we have d≤k, because E=k−d−kj(1−d/m). Likewise F=k(1−d)−j(1−kd/m) or, more conveniently, F=k−j−kd(1−j/m). For k≥1 the condition F≥0 implies d≤1 since D≤dj/k, so F≤(k−j)(1−d), with j<d≤k. For j>0 both bounds on d are strict. We treat j=0 separately below.

Assume j>0 and put U=dj/k. Then D<U. In the high case k≥1 take l=max(0,d+j/k−1), K=k, and in the low case k≤1 take l=max(0,d/k+j−1), K=1. Then l≤D by F or E. For 0<w≤K the coefficient of D² in H is w(w−4k).

At the lower endpoint when l>0 the value is a square by substitution. Its square root up to sign is

    −dk+jkw+jk−jw−k²+k        (high)
    (dkw+dk−dw−jk−k²+k)/k     (low).

At l=0 put R=1+(k−1)w≥0. In the high case k+(1−w)(1−d−j)≥kd+Rj/k since the difference is (1+k−w)(1−d−j/k). In the low case the same left hand side is at least d+Rj as the difference is k−d−kj+(1−w)(1−d−2j+kj). Here j≤k/(1+k)≤1/2, so the last coefficient is at least (1−k)(1−2j). Squaring gives H(0,w)≥0.

To check the upper endpoint define M(D,K)=P(P+k+D−PK)+2(dj+PD)(k−1). Then

    H(D,w)=H(D,K)+2(K−w)M(D,K)+P²(K−w)².

Use B(a,v)=(a−v)²+(1−a)(1−v)(1+a+v−3av)>0 for 0≤v<a<1. Direct expansion in the high case gives

    H(U,k)=B(d,j)+2(k−1)[d(1−j)²+j(1−d)²]+(k−1)²(d−j)²,
    kM(U,k)=(1−d)(1−j)(1+dj)+(k−1)(1−d²+dj−j²)
              +(k−1)²[d(1−d)+j(1−j)].

In the low case write a=d/k, v=j/k. Then

    H(U,1)/k²=B(a,v)+4(1−k)av(1−a)(1−v),
    M(U,1)/k=(1−av)(1−k(a+v−av))+2k²av(1−a)(1−v).

Thus H(U,w)>0. Concavity gives strict positivity for l<D<U when w≤4k. If D=l>0 use the lower squares. The low numerator is nonincreasing in w and at w=1 equals (k−d)(1−k)+k(d−j)>0. The high expression is nondecreasing in w and at w=k equals −k[(d−j)+(k−1)(1−j)]<0. This handles equality in a residue test.

The remaining low case k≤1/4 follows by applying the preceding identity with K=1 directly at D. The function H(D,1) decreases up to U because its quadratic coefficient is 1−4k≥0 and its derivative at U is −2k[1−2k(a+v)−(1−4k)av]≤0. The function M(D,1) is concave with coefficient 2k−1 and M(0,1)=k(1−d−j)−2(1−k)dj≥k(1−4k)≥0. Thus H(D,w)>0 here too.

If j=0 then D=0, y=0, and the second determinant equation gives (k+1−d)z²=k−d. Consequently c=(1−d)/(k+1−d) and 0≤c≤1, kc≤1 as required.

## Conclusion

In all cases c≤1 and kc≤1. Since z²≤1, squaring the relation for t and simplifying by the preceding identities gives, when c>0,

    (k²−t²)A₀=k²(1+b(1−z²))>0.

Hence |t|c≤1. This last weak inequality is automatic for c=0. Thus bc≤1/|n|. Also √(1+bc)≤√(m/k). The strict inequality d+j>2√(m/k)|y| gives

    x² < (√(1+bc)−|y|)².

Here |y|<1≤√(1+bc) since y²=dj k/m<1. Therefore |x|+|y|<√(1+bc)≤√(1+1/|n|).
