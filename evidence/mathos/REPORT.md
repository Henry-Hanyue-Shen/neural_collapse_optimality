# Independent adversarial review: Fang et al. and Zhu et al.

## Executive verdict

All ten claims A1–A6 and B1–B4 are **CONFIRMED**, including the boundary cases. Part C is resolved below as well. The two conclusions about the published proofs are correct:

1. **Fang–He–Long–Su:**  the printed choice of  $C_b$  makes the final tangent too loose by a nonzero amount for  $K\ge3$ . Its alleged attainment at the ETF is false, and its full equality system is inconsistent. Replacing  $C_b$  by  $(K-1)e^{-s/(K-1)}$  repairs the argument. The theorem itself is true.
2. **Zhu et al.:**  a regularized global minimizer exists for every positive choice of the regularizers, but it need not be nonzero. It is nonzero exactly when
 $K^2n\lambda_W\lambda_H<1$ . Otherwise  $W=H=0$  and the normalized ETF matrix is undefined. The published endpoint argument for  $\xi$  does not rule out  $\rho=0$ .

For Part C, the optimal feature norm is **strictly decreasing**, not increasing, in $\lambda_H$ on the nonzero branch and is zero above the threshold. Nevertheless, every prescribed positive norm is attained at a unique $\lambda_H$ below the threshold. Thus the later paper's norm-prescription step survives, although its stated monotonicity does not.

All derivations below are hand derivations. Explicit numerical parameter choices are used only to exhibit counterexamples.

### Verdict table

| Claim | Verdict | Reason, with section |
|---|---|---|
| A1 | **CONFIRMED** | ETF logits are $s$ on the label coordinate and $-s/(K-1)$ off it; hence gap $T$ and loss $\log(1+(K-1)e^{-T})$. §A.1 |
| A2 | **CONFIRMED** | The printed Jensen equality gap is $T+\log(K-1)$, which differs from the ETF gap for $K\ge3$. §A.2 |
| A3 | **CONFIRMED** | Direct simplification gives $L_0=\log(1+e^{-T})+q\log(K-1)$. It is valid but strictly weaker than the ETF value for $K\ge3$, with equality at $K=2$. §A.3 |
| A4 | **CONFIRMED** | Jensen equality at every sample would make every margin $T+\log(K-1)$, whereas equality in the final step requires average margin $T$. No attainment point exists for $K\ge3$. §A.4 |
| A5 | **CONFIRMED** | The proposed corrected $C_b$ moves the tangent point to $u=T$, yields exactly the ETF value, and gives the softmax weights stated in the claim. §A.5 |
| A6 | **CONFIRMED** | A strict logit tangent bound and a centered Cauchy–Schwarz margin bound prove the exact minimum and the full equality characterization. §A.6 |
| B1 | **CONFIRMED** | Continuity and coercivity suffice for $\lambda_b>0$; a zero-mean bias slice and a bounded-sublevel argument also cover $\lambda_b=0$. §B.1 |
| B2 | **CONFIRMED** | The constrained result with arbitrary bias, an equal-energy ETF competitor, and scaling balance force every listed geometric and bias equality, including the $\rho=0$ branch. §B.2 |
| B3 | **CONFIRMED** | The global problem reduces to a strictly convex $\xi$ on $[0,\infty)$. The sign of $\xi'(0)$ gives exactly the stated threshold; $\rho=0$ is the unique scalar minimizer at and above it. §B.3 |
| B4 | **CONFIRMED** | Stationarity gives $e^g+K-1=1/\sqrt{n\lambda_W\lambda_H}$. Hong–Ling's $N=Kn$ and $\bar Z=a(KI-J)$ give literally $g=Ka$ and the same threshold. §B.4 |
| C: exact norm and monotonicity | **CONFIRMED** | The exact norm is strictly decreasing in $\lambda_H$ on the nonzero branch, diverges as $\lambda_H\to0$, goes continuously to zero at the threshold, and remains zero thereafter. §C |
| C: every positive target norm is attainable | **CONFIRMED** | There is a unique subthreshold $\lambda_H$ for each target $c>0$. §C |
| Cited 2025 increasing/infinite-limit monotonicity | **REFUTED** | It is opposite to the exact subthreshold dependence; an exact counterexample is in §C. |
| Lean faithfulness (quoted statements only) | **CONFIRMED** | The quoted formulas faithfully express the proved geometric theorem, the corrected threshold, and the conditional ETF clause. No Lean proof audit was possible because no Lean sources were supplied. §D |

---

## A. Fang et al.: exact calculations and a complete repaired proof

Throughout Part A put

$$
s=\sqrt{E_HE_W}>0,
\qquad T=\frac{K}{K-1}s,
\qquad \phi(t)=\log\!\left(1+(K-1)e^{-t}\right).
$$

### A.1 The ETF value: A1

At $w_k=\sqrt{E_W}m_k$ and $h_{k,i}=\sqrt{E_H}m_k$, the label logit is

$$
\langle w_k,h_{k,i}\rangle=s,
$$

and every off-label logit is $-s/(K-1)$. Therefore every off-label gap is

$$
s+\frac{s}{K-1}=\frac{Ks}{K-1}=T.
$$

The loss is consequently

$$
\log\!\left(e^s+(K-1)e^{-s/(K-1)}\right)-s
=\log\!\left(1+(K-1)e^{-T}\right)=\phi(T).
$$

Both norm constraints are tight. This proves A1 and supplies a feasible point of value $\phi(T)$.

### A.2 The printed Jensen equality condition: A2

Write $A=C_a$, $B=C_b$, and $c=C_c=B/((A+B)(K-1))$. The Jensen weights are

$$
\alpha=\frac{A}{A+B},\qquad
q=\frac{B}{A+B},\qquad c=\frac{q}{K-1},
$$

so $\alpha+(K-1)c=1$. Strict concavity gives equality exactly when all entropy-normalized arguments agree, equivalently when all off-label gaps equal

$$
u:=\log\!\frac{A(K-1)}{B}. \tag{A1}
$$

For the printed $A=e^s$ and $B=e^{-s/(K-1)}$,

$$
u=s+\frac{s}{K-1}+\log(K-1)=T+\log(K-1).
$$

At the ETF, §A.1 shows that all these gaps are $T$. Equality therefore holds there only when $\log(K-1)=0$, i.e. $K=2$. For $K\ge3$ the published assertion that its bound reduces to equality at the theorem configuration is false.

There is no notational escape here: the published $z(k)$ in this step is the exponentiated logit, exactly the $x_k$ in the question. Treating it instead as an exponentiated logit with a different scale changes the displayed CE expression. A common additive shift of all raw logits changes neither CE nor any gap and cannot remove $\log(K-1)$.

### A.3 The value and strict slack of the printed bound: A3

Since $B/A=e^{-T}$,

$$
q=\frac{e^{-T}}{1+e^{-T}}.
$$

Substituting $c=q/(K-1)$ in the definition of $C_d$ gives

$$
C_d=-\alpha\log\alpha-q\log q+q\log(K-1).
$$

Using $-qT=-q\log(A/B)$ and simplifying yields the claimed formula

$$
L_0=-qT+C_d
=\log(1+e^{-T})+q\log(K-1). \tag{A2}
$$

It is a valid lower bound: no equality claim is needed for Jensen or for the later quadratic inequalities. To measure its slack, set $r=K-1$ and $v=e^{-T}$, so $q=v/(1+v)$ and

$$
\begin{aligned}
\phi(T)-L_0
&=\log\frac{1+rv}{1+v}-q\log r\\
&=\log(1+(r-1)q)-q\log r\\
&=\log\!\bigl(qr+(1-q)\cdot1\bigr)
-q\log r-(1-q)\log1\\
&>0 \qquad(r>1),
\end{aligned}
$$

by strict concavity of $\log$ and $0<q<1$. For $r=1$ the difference is zero. This proves A3 exactly.

A useful equivalent derivation also explains the repair. For arbitrary positive $A,B$, define $u$ by (A1). The CE bound is a tangent to $\phi$ at $u$, and the final scalar bound is

$$
L_0=\phi(u)+\beta(u)(u-T),
\qquad
\beta(u)=\frac{(K-1)e^{-u}}{1+(K-1)e^{-u}}
=\frac{B}{A+B}. \tag{A3}
$$

Indeed, evaluating the Jensen inequality at its own equality point gives $C_d=\phi(u)+\beta(u)u$. The printed constants have $u=T+\log(K-1)$, so (A3) also gives (A2) immediately.

### A.4 Its equality system is empty: A4

If a feasible point attained the published $L_0$, Jensen equality would hold for every sample. By §A.2, every sample margin would then be $T+\log(K-1)$, so their average would also have that value. Equality in the final quadratic step, however, requires the average margin to equal $T$. Since the coefficient $q$ is strictly positive, these conditions can coexist only if

$$
T+\log(K-1)=T.
$$

That is impossible for $K\ge3$. This proves nonattainment directly, without assuming any part of the correct ETF theorem. For $K=2$ the two conditions agree and the ETF does attain the bound.

The printed lower bound is true but strictly below the actual minimum for $K\ge3$, and its final assertion of attainment is false. Consequently the printed proof does not establish the theorem for $K\ge3$.

### A.5 The factor-of-$(K-1)$ repair: A5

Keep $A=e^s$ but set

$$
B=(K-1)e^{-s/(K-1)}.
$$

Then (A1) gives $u=T$, so (A3) gives

$$
L_0=\phi(T).
$$

The Jensen equality gaps become exactly the ETF gaps $T$. The corresponding label and each off-label Jensen weights are

$$
\frac{A}{A+B}=\frac1{1+(K-1)e^{-T}},
\qquad
C_c=\frac{B}{(A+B)(K-1)}
=\frac{e^{-T}}{1+(K-1)e^{-T}},
$$

respectively, which are precisely the softmax probabilities at the collapsed ETF configuration. The quadratic equality conditions are the same ones analyzed in §A.6 and are compatible with these logit equalities. Thus A5 is correct. Equivalently, leaving $B$ unchanged and replacing $A$ by $e^s/(K-1)$ would also give $u=T$.

Changing only $C_c$ cannot repair the text: preserving a Jensen inequality for all positive $x_j$ requires $\alpha+(K-1)C_c=1$, and equality at the ETF forces the weights above. The printed $A,B$ instead force a different label weight for $K\ge3$. There is therefore no consistent reading of $C_c$ or of raw/exponentiated logits that makes the original attainment step true as printed.

### A.6 A complete independent proof of the theorem and every equality case

Define the sample margin

$$
\mu_{k,i}=z_k-\frac1{K-1}\sum_{j\ne k}z_j,
\qquad z=W h_{k,i}.
$$

#### Step 1: a strict logit bound

AM–GM on the off-label exponentials gives

$$
CE(z,k)=\log\!\left(1+\sum_{j\ne k}e^{z_j-z_k}\right)
\ge\phi(\mu_{k,i}), \tag{A4}
$$

with equality iff all $z_j-z_k$, $j\ne k$, agree. Now

$$
\phi'(t)=-\beta(t),
\qquad
\phi''(t)=\frac{(K-1)e^{-t}}{(1+(K-1)e^{-t})^2}>0.
$$

Strict convexity gives the tangent inequality

$$
CE(z,k)\ge \phi(T)-\beta(T)(\mu_{k,i}-T). \tag{A5}
$$

Equality in (A5), including the AM–GM condition, holds iff

$$
z_k-z_j=T\quad\text{for every }j\ne k. \tag{A6}
$$

Averaging (A5), with $\bar\mu=N^{-1}\sum_{k,i}\mu_{k,i}$, gives

$$
\mathcal L(W,H)\ge\phi(T)-\beta(T)(\bar\mu-T). \tag{A7}
$$

#### Step 2: the average margin is at most $T$

Let $\bar h_k=n^{-1}\sum_i h_{k,i}$, $\bar h=K^{-1}\sum_k\bar h_k$, and $\bar w=K^{-1}\sum_kw_k$. Expanding the K×K sum and using the definitions of the two means gives the exact identity

$$
\bar\mu=\frac1{K-1}\sum_k
(w_k-\bar w)^\top(\bar h_k-\bar h). \tag{A8}
$$

Two variance identities yield

$$
A_W:=\sum_k\|w_k-\bar w\|^2
\le\sum_k\|w_k\|^2\le KE_W, \tag{A9}
$$

and, using Jensen within each class and then dropping the global-mean square,

$$
A_H:=\sum_k\|\bar h_k-\bar h\|^2
\le\frac1n\sum_{k,i}\|h_{k,i}\|^2\le KE_H. \tag{A10}
$$

Cauchy–Schwarz therefore gives

$$
\bar\mu\le\frac{\sqrt{A_WA_H}}{K-1}
\le\frac{K\sqrt{E_WE_H}}{K-1}=T. \tag{A11}
$$

Since $\beta(T)>0$, (A7) and (A11) prove the universal lower bound

$$
\mathcal L(W,H)\ge\phi(T).
$$

A.1 showed attainment for $p\ge K-1$. The minimum exists and equals $\phi(T)$.

#### Step 3: every minimizer has the stated form, and nothing else does

Suppose equality holds throughout. First, equality in the last step of (A7) forces $\bar\mu=T$. Equality of the average in (A5) forces equality for every sample, so (A6) holds for every $(k,i)$.

Equality in (A9)–(A11) then forces all of the following:

- $\bar w=0$  and  $\sum_k\|w_k\|^2=KE_W$ ;
- $\bar h=0$  and  $n^{-1}\sum_{k,i}\|h_{k,i}\|^2=KE_H$ ;
- $h_{k,i}=\bar h_k$  for every  $i$  (equality in every within-class Jensen step);
- the flattened centered class-mean vector is a positive multiple of the flattened classifier vector in the Cauchy–Schwarz equality. Comparing the two tight energies fixes the multiple, so

$$
h_{k,i}=\bar h_k=cw_k,
\qquad c=\sqrt{E_H/E_W}. \tag{A12}
$$

In particular $\sum_kw_k=0$. The margin formula simplifies to

$$
T=\mu_{k,i}=\frac{cK}{K-1}\|w_k\|^2.
$$

Because $cE_W=s$, this gives $\|w_k\|^2=E_W$ for every $k$. The remaining gap equalities in (A6) become

$$
T=c\bigl(\|w_k\|^2-w_k^\top w_j\bigr),
$$

hence

$$
w_k^\top w_j=-\frac{E_W}{K-1}\qquad(k\ne j). \tag{A13}
$$

Thus $m_k=w_k/\sqrt{E_W}$ is a simplex ETF, and

$$
w_k=\sqrt{E_W}m_k,
\qquad h_{k,i}=cw_k=\sqrt{E_H}m_k.
$$

Conversely, A.1 shows every such point has loss $\phi(T)$. This proves A6 with its complete equality case.

---

## B. Zhu et al.: existence, geometry, and the exact nonzero threshold

Write

$$
\alpha=\sqrt{\frac{\lambda_W}{\lambda_Hn}}>0,
\qquad
P=K^2n\lambda_W\lambda_H.
$$

### B.1 Global existence: B1

For $\lambda_b>0$, continuity and

$$
f(W,H,b)\ge\frac{\lambda_W}{2}\|W\|_F^2+
\frac{\lambda_H}{2}\|H\|_F^2+
\frac{\lambda_b}{2}\|b\|^2
$$

make every nonempty sublevel set closed and bounded. Hence a global minimizer exists.

The result also holds for $\lambda_b=0$. A common shift $b\mapsto b+c\mathbf1$ changes no logit gap and no CE, so normalize $\sum_kb_k=0$. On a fixed sublevel set, $W,H$ are bounded by their penalties, hence all entries of $X_{k,i}=Wh_{k,i}$ are bounded by some constant $C$. Let $R=\max_kb_k-\min_kb_k$ and choose $k$ attaining the minimum and $\ell$ attaining the maximum. For each sample of class $k$,

$$
CE(X_{k,i}+b,k)\ge b_\ell-b_k+X_{\ell,k,i}-X_{k,k,i}\ge R-2C.
$$

All other cross entropies are nonnegative, so the average data loss is at least $(R-2C)/K$. Thus $R$ is bounded on the sublevel set. On the zero-mean slice, $\|b\|_\infty\le R$, so $b$ is bounded too. The same compactness argument proves existence. B1 is therefore confirmed under both the published and the quoted Lean hypotheses.

### B.2 All global minimizers satisfy the raw geometry: B2

First extend §A.6 to arbitrary bias. For each sample the tangent bound is unchanged with $z=Wh_{k,i}+b$. Its bias contribution to the average margin vanishes because

$$
\sum_k\left(b_k-\frac1{K-1}\sum_{j\ne k}b_j\right)=0.
$$

The same constrained lower bound $\phi(T)$ holds. Its equality analysis initially gives $h_{k,i}=cw_k$, $\sum_kw_k=0$, tight energies, and samplewise gap equalities. If $G=WW^\top$, these gap equalities say

$$
c(G_{kk}-G_{kj})+b_k-b_j=T\qquad(k\ne j). \tag{B1}
$$

Summing (B1) over $j\ne k$ and using $G\mathbf1=0$ yields, with $\beta_k=b_k-K^{-1}\sum_\ell b_\ell$,

$$
cG_{kk}+\beta_k=\frac{K-1}{K}T=s. \tag{B2}
$$

Subtracting two instances of (B2) and substituting back into (B1) shows all $G_{kk}$ agree; (B2) then gives all $\beta_k$ equal, hence zero because $\sum_k\beta_k=0$. The bias is constant. Tight classifier energy gives $G_{kk}=E_W$, and the remaining gap equations and zero row sums give $G_{kj}=-E_W/(K-1)$ off diagonal. Conversely this geometry and constant bias clearly give equality. The biased constrained equality case is all of these conditions simultaneously.

Now let $(W,H,b)$ be a global minimizer and put $\rho=\|W\|_F^2$, $Q=\|H\|_F^2$. If exactly one of $W,H$ is zero, zeroing the other leaves its data loss unchanged and strictly lowers its penalty. Therefore either both are zero or both are nonzero.

If both are nonzero, use the constrained result at the point's own energies

$$
E_W=\rho/K,\qquad E_H=Q/(Kn).
$$

An ETF point with exactly those energies and zero bias is feasible because $d\ge K-1$ and has exactly the same $W,H$ penalties and no larger bias penalty. Global minimality therefore forces equality in the constrained bound, all of its equality conditions above, and $\lambda_b\|b\|^2=0$. This proves within-class collapse, centering, the ETF Gram formulas, and constant bias, with $b=0$ if $\lambda_b>0$.

It remains to identify $c$. Along $(tW,H/t,b)$, $t>0$, all logits are unchanged. Minimizing the penalty at $t=1$ gives

$$
\lambda_W\rho=\lambda_HQ. \tag{B3}
$$

Consequently

$$
c^2=\frac{E_H}{E_W}=\frac{Q}{n\rho}
=\frac{\lambda_W}{\lambda_Hn}=\alpha^2,
$$

so $h_{k,i}=\alpha w_k$. Also $\|w_k\|^2=\rho/K$ and $\langle w_k,w_\ell\rangle=-\rho/(K(K-1))$ off diagonal.

If $W=H=0$, all those algebraic clauses hold trivially. The remaining objective is

$$
\log\sum_j e^{b_j}-\frac1K\sum_kb_k+\frac{\lambda_b}{2}\|b\|^2
=\log K+\log\!\left(\frac1K\sum_j e^{b_j-\bar b}\right)+\frac{\lambda_b}{2}\|b\|^2.
$$

Jensen makes the second term nonnegative, with equality iff $b$ is constant. If $\lambda_b>0$, the unique bias minimizer is $b=0$; if $\lambda_b=0$, every $b=a\mathbf1$ is minimizing. B2 is verified in both branches. What fails at $\rho=0$ is only the extra normalization by the zero common row norm.

### B.3 Complete proof of the threshold and all equality cases: B3

For $\rho\ge0$, construct a collapsed ETF ray with $\|w_k\|^2=\rho/K$, $h_{k,i}=\alpha w_k$, and zero constant bias. Its common gap is

$$
g=\frac{\alpha\rho}{K-1},
$$

its two penalties add to $\lambda_W\rho$, and its objective is exactly

$$
\xi(\rho)=\log\!\left(1+(K-1)e^{-\alpha\rho/(K-1)}\right)+\lambda_W\rho.
$$

B2 and the equal-energy competitor argument show conversely that the global value of $f$ is $\min_{\rho\ge0}\xi(\rho)$, and that the $\rho$ of every global minimizer is a scalar minimizer.

Writing $g=\alpha\rho/(K-1)$, direct differentiation gives

$$
\xi'(\rho)=\lambda_W-\frac{\alpha}{e^g+K-1}, \tag{B4}
$$

and

$$
\xi''(\rho)=\frac{\alpha^2e^g}{(K-1)(e^g+K-1)^2}>0. \tag{B5}
$$

Thus $\xi$ is strictly convex and has a unique minimizer on $[0,\infty)$. Also $\xi'(\rho)\to\lambda_W>0$ as $\rho\to\infty$, and the endpoint facts quoted in the paper are true. The decisive information omitted there is

$$
\xi'(0)=\lambda_W-\frac{\alpha}{K}
=\lambda_W-\frac1K\sqrt{\frac{\lambda_W}{\lambda_Hn}}. \tag{B6}
$$

Its sign is exactly determined by $P$:

$$
\xi'(0)<0\iff K\lambda_W<\alpha
\iff K^2n\lambda_W\lambda_H<1
\iff P<1. \tag{B7}
$$

There are three cases.

1. **$P<1$** **.**  The derivative is negative at zero and tends to  $\lambda_W>0$ . Strict convexity gives exactly one stationary point  $\rho_*>0$ , which is the unique scalar and full-problem energy minimizer. Every global minimizer has  $\rho=\rho_*>0$ ; B2 then supplies its simplex ETF after normalization.
2. **$P>1$** **.**   $\xi'(0)>0$ , and  $\xi'$  is strictly increasing, so  $\xi$  is strictly increasing from its minimum at zero. Hence every global minimizer has  $\rho=0$ , and therefore  $W=H=0$ .
3. **$P=1$** **.**   $\xi'(0)=0$ , but strict convexity still gives  $\xi'(\rho)>0$  for every  $\rho>0$ . There is no flat or second minimum: the unique scalar minimizer is again  $\rho=0$ , and  $W=H=0$  at every full minimizer.

At $P\ge1$, the value at $W=H=0$ with minimizing bias is $\log K$. The bias analysis in §B.2 gives $b=0$ for $\lambda_b>0$ and precisely arbitrary constant biases for $\lambda_b=0$. This proves every assertion in B3, including its boundary case and complete high-regularization equality case.

An explicit counterexample to the unqualified printed simplex clause is

$$
K=2,\qquad n=1,\qquad \lambda_W=\lambda_H=1,\qquad \lambda_b>0.
$$

Here $P=4$ and

$$
\xi(\rho)=\log(1+e^{-\rho})+\rho,
\qquad
\xi'(\rho)=\frac{e^\rho}{e^\rho+1}>0.
$$

Thus the unique full minimizer is $W=H=b=0$, with value $\log2$. The two row norms have their common value $w^*=0$, but $M=(1/w^*)W^\top$ is undefined. No reading of “finite $\rho$” changes this: zero is finite. The endpoint observations alone show only a minimizer in $[0,\infty)$, not one in $(0,\infty)$. The theorem needs the extra hypothesis $P<1$ for the normalized simplex clause, or that clause must be made conditional on $\rho>0$.

### B.4 The exact gap and the Hong–Ling comparison: B4

Assume $P<1$. Since $g=\alpha\rho/(K-1)$, stationarity in (B4) gives

$$
\lambda_W=\frac{\alpha}{e^g+K-1}.
$$

But $\alpha/\lambda_W=1/\sqrt{n\lambda_W\lambda_H}$, hence

$$
\boxed{e^g=\frac1{\sqrt{n\lambda_W\lambda_H}}-(K-1)}. \tag{B8}
$$

Under $P<1$ the right side is strictly greater than one, so $g>0$. Also

$$
\rho_*=\frac{K-1}{\alpha}g. \tag{B9}
$$

At $P=1$, formula (B8) degenerates consistently to $g=0$ and $\rho=0$, but it is not a nonzero solution. For $P>1$ the logarithm form must not be used; its argument is less than one and can be nonpositive.

For Hong–Ling, set $N=Kn$ and $\lambda_Z=\sqrt{\lambda_W\lambda_H}$. Their threshold is

$$
N\lambda_Z<\sqrt{N/K}
\iff K\sqrt{n}\lambda_Z<1
\iff P<1.
$$

Their balanced prediction matrix $\bar Z=a(KI-J)$ has diagonal $(K-1)a$ and off-diagonal $-a$, so its gap is $Ka$. Moreover,

$$
Ka=\log\!\left(\frac{\sqrt K}{\sqrt N\lambda_Z}-K+1\right)
=\log\!\left(\frac1{\sqrt{n\lambda_W\lambda_H}}-(K-1)\right)=g.
$$

Thus $g=Ka$ exactly, and $a=0$ gives the same zero/nonzero threshold. The Hong–Ling transcription in the question is consistent with arXiv v2, Theorem 3.1(c). This comparison is also an independent check on all factors of $K$ and $\sqrt n$.

There is no alternative reading of Zhu's Theorem 3.1 that makes its normalized ETF clause correct for every $\lambda_W,\lambda_H>0$: at $P\ge1$ the actual minimizers have zero classifier norm. The raw, unnormalized geometric clauses in B2 remain valid; only the normalization and claim of nontrivial collapse fail.

---

## C. Exact dependence of the optimal feature norm on $\lambda_H$

Fix $K,n,\lambda_W$ and put

$$
\delta=\sqrt{n\lambda_W\lambda_H},
\qquad
\lambda_H^{\mathrm{th}}=\frac1{K^2n\lambda_W}.
$$

Thus $P<1$ iff $\delta<1/K$, equivalently $\lambda_H<\lambda_H^{\mathrm{th}}$. Let $R(\lambda_H)=\|h_{k,i}\|$ at a global minimizer; B2 shows it is independent of $k,i$.

On the nonzero branch, $h_{k,i}=\alpha w_k$ and $\|w_k\|^2=\rho/K$, so

$$
R^2=\frac{\alpha^2\rho}{K}.
$$

Using $\rho=(K-1)g/\alpha$ and $\alpha=\lambda_W/\delta$, together with (B8), gives

$$
\boxed{
R(\lambda_H)^2=
\frac{(K-1)\lambda_W}{K\delta}
\log\!\left(\frac1\delta-(K-1)\right),
\qquad 0<\delta<\frac1K.} \tag{C1}
$$

Equivalently,

$$
R^2=\frac{K-1}{K}\sqrt{\frac{\lambda_W}{n\lambda_H}}
\log\!\left(\frac1{\sqrt{n\lambda_W\lambda_H}}-(K-1)\right).
$$

For $\lambda_H\ge\lambda_H^{\mathrm{th}}$, B3 gives $R=0$. At the threshold, (C1) also tends to zero, so $R$ is continuous there.

For $0<\delta<1/K$,

$$
D(\delta):=\frac1\delta-(K-1)>1.
$$

As $\lambda_H$ increases, $\delta$ strictly increases, $1/\delta$ strictly decreases, and $\log D(\delta)$ is positive and strictly decreases from $+\infty$ to $0$. Therefore the product in (C1) is strictly decreasing in $\lambda_H$ on the whole nonzero branch. This argument needs no derivative sign estimate.

The limiting behavior follows immediately:

$$
R(\lambda_H)^2
\sim\frac{(K-1)\lambda_W}{K}\frac{\log(1/\delta)}{\delta}
\longrightarrow+\infty
\qquad(\lambda_H\to0^+), \tag{C2}
$$

and

$$
R(\lambda_H)^2\longrightarrow0
\qquad(\lambda_H\uparrow\lambda_H^{\mathrm{th}}). \tag{C3}
$$

Thus:

- $R$  is strictly decreasing on  $(0,\lambda_H^{\mathrm{th}})$ , nonincreasing on all of  $(0,\infty)$ , and identically zero on  $[\lambda_H^{\mathrm{th}},\infty)$ ;
- its range on the nonzero branch is  $(0,\infty)$ , and its full range is  $[0,\infty)$ ;
- for every target  $c>0$  there is exactly one  $\lambda_H\in(0,\lambda_H^{\mathrm{th}})$  with  $R=c$ ;
- for  $c=0$ , precisely the parameters  $\lambda_H\ge\lambda_H^{\mathrm{th}}$  work.

For a target $c>0$, the unique parameter can be described implicitly by solving (C1) for $\delta\in(0,1/K)$ and then setting $\lambda_H=\delta^2/(n\lambda_W)$. No further monotonicity assumption is needed.

An exact counterexample to increasing monotonicity is $K=2$, $n=1$, $\lambda_W=1$. Then $\lambda_H^{\mathrm{th}}=1/4$, and

$$
R(1/16)^2=2\log3,
\qquad
R(1/9)^2=\frac32\log2,
\qquad R(1/4)=0.
$$

Since $1/16<1/9$ but $2\log3>(3/2)\log2$ (equivalently $3^4>2^3$), the norm strictly decreases before reaching its zero plateau.

Accordingly, a statement that the optimal feature size increases without bound as $\lambda_H$ increases is false: it decreases continuously to zero at the finite threshold and is zero thereafter. But the separate conclusion needed to prescribe a positive target norm $\sqrt d$ is true: there is a unique $\lambda_H$ below the threshold attaining it, so the full nonzero ETF characterization applies at that parameter. The choice of $\lambda_b$ does not alter these feature norms.

---

## D. Faithfulness of the quoted Lean statements and additional observations

### D.1 Fang statement

The hypotheses `hK`, `hn`, and `hp` say exactly $K\ge2$, $n\ge1$, and $p\ge K-1$. The right side of the `iff` says there is a simplex ETF $M$ with

$$
H_{k,i}=\sqrt{E_H}M_k,
\qquad
H_{k,i}=\sqrt{E_H/E_W}W_k.
$$

Substituting gives $W_k=\sqrt{E_W}M_k$. Together with `lpIsMinimizer`, this is exactly the strengthened conclusion proved in §A.6: every minimizer has this form and every such form is a minimizer. It is stronger than the published forward-only quotation: the reverse implication also proves feasibility and attainment, and existence of an ETF then gives existence of a global minimizer. The displayed minimal value is exactly $\phi(T)$. The set-valued characterization does not assert literal uniqueness of $(W,H)$ or of the representing ETF; common orthogonal rotations remain.

### D.2 Zhu statements

The geometric theorem matches B2, including $\lambda_b\ge0$ and constant bias with $b_0=0\lor\lambda_b=0$. Crucially, it does **not** divide by a common row norm or assert positivity of $\rho$. The nontriviality theorem then adds exactly

$$
0<\rho\iff K^2n\lambda_W\lambda_H<1
$$

and conditions the simplex ETF assertion on $0<\rho$. This is precisely the corrected statement proved in §§B.2–B.3. B4 is absent from the quoted Lean declarations; its confirmation here is the independent hand derivation in §B.4.

Only the quoted statements, not their proofs or auxiliary definitions, were available in this review. I therefore make no claim to have compiled the Lean development or audited `lpIsMinimizer`, `ufmObjective`, or `IsSimplexETF` beyond their supplied meanings.

### D.3 Other source-level observations

- In Fang's Appendix A, the normalization  $C_c=C_b/((C_a+C_b)(K-1))$  and the subsequent printed choices of  $C_a,C_b$  occur exactly as transcribed. The error is not introduced by changing exponentiated logits to raw logits in the question.
- The accepted arXiv-v3 TeX has an additional literal omission when it specializes its Jensen equality: it writes inner products where exponentiated inner products are required, and then takes logarithms. Raw inner products can be negative. The coherent repair is exactly the  $x_j=e^{z_j}$  reading used in this review; after that repair, the separate factor-of- $(K-1)$  error remains unchanged.
- A supporting lemma in the same TeX also prints  $\theta_k=\sqrt{E_W/E_H}\,w_k$  once, although the preceding and following displays require  $\theta_k=\sqrt{E_H/E_W}\,w_k$ . This reciprocal-scale typo is independent of A2–A5 and is bypassed by §A.6.
- The NeurIPS proceedings statement has  $d\ge K-1$  (despite an English lead-in saying “no smaller than  $K$ ”). The arXiv v1 restatement in its Appendix B uses  $d>K$ . This dimension difference does not affect the regularization threshold, and the ETF constructions used here need only  $d\ge K-1$ .
- Zhu's proof calls  $f$  coercive and infers a finite global minimizer; strictly, existence uses continuity plus compactness of a sublevel set, as supplied in §B.1. That minor omission is independent of the substantive failure to prove  $\rho>0$ . For the extension  $\lambda_b=0$ , the unshifted objective is not coercive in the common-bias direction, which is why §B.1 treats that extension separately.
- Supplement Lemma D.4 ends a constant-bias argument with “for some  $b>0$ ”; only  $b\in\mathbb R$  follows at that point. Under  $\lambda_b>0$  the minimizing constant is zero, and under  $\lambda_b=0$  every real constant is allowed. This is a sign/quantifier typo.
- The corrected Fang proof shows that only the final tightness/attainment assertion is wrong for  $K\ge3$ ; its weaker inequality  $L_0$  remains valid. At  $K=2$ , the original constants already coincide with the repaired ones.

## Primary sources checked

1. Fang, He, Long, Su,  *Exploring deep neural networks via layer-peeled model* ,  [arXiv:2101.12699v3](https://arxiv.org/pdf/2101.12699v3) , SI Appendix A, proof of Theorem 1 (especially equations (21)–(30)); also  [PNAS DOI](https://doi.org/10.1073/pnas.2103091118) .
2. Zhu et al.,  *A Geometric Analysis of Neural Collapse with Unconstrained Features* ,  [NeurIPS 2021 proceedings](https://proceedings.neurips.cc/paper/2021/file/f92586a25bb3145facd64ab20fd554ff-Paper.pdf) , Theorem 3.1, its  [official supplement](https://proceedings.neurips.cc/paper_files/paper/2021/file/f92586a25bb3145facd64ab20fd554ff-Supplemental.pdf) , Appendix D, and  [arXiv:2105.02375v1](https://arxiv.org/pdf/2105.02375v1) , Appendix B.
3. Hong and Ling,  *Neural Collapse for Unconstrained Feature Model under Cross-entropy Loss with Imbalanced Data* ,  [arXiv:2309.09725v2](https://arxiv.org/html/2309.09725v2#S3.Thmtheorem1) , Theorem 3.1(c).
