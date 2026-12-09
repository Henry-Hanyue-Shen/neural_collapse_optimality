# Later literature on the regularised CE unconstrained features model (UFM): working notes

Reference normalisation (Zhu et al. 2021, eq. (4)):
f = (1/(Kn)) sum CE(W h_{k,i} + b, y_k) + (lW/2)||W||_F^2 + (lH/2)||H||_F^2 + (lb/2)||b||^2,
n = examples per class, N = Kn. Claim P1: the minimiser is 0 iff K^2 n lW lH >= 1.

All documents were opened in this task (arXiv PDF read page by page, or arXiv HTML read through WebFetch).
Where only WebFetch extraction was used (HTML), the wording was not checked by eye; marked [HTML-extract].

---

## 0. Zhu, Ding, Zhou, Li, You, Sulam, Qu, arXiv:2105.02375 (latest arXiv PDF), for reference
- Eq. (4) is the objective above. Theorem 3.1 assumes "d >= K" and balanced data, no condition on lambdas.
  Its conclusion normalises by w* : M := (1/w*) U W*^T with M^T M = K/(K-1)(I - 11^T/K) (eq. (6)), so it is undefined when w* = 0.
- The Remark after Thm 3.1 ("Relationship between Class Number K and Feature Dimension d"): "The requirement that d >= K is
  necessary for Theorem 3.1 to hold, simply because K vectors in R^d cannot form a K-Simplex ETF if K > d."
- Table 1 / p.8: no mention of a zero solution.

## 1. Hong, Ling, "Neural Collapse for UFM under Cross-entropy Loss with Imbalanced Data", arXiv:2309.09725v2 (24 Oct 2023); published JMLR 25(192), 2024 (JMLR site did not resolve from here; read arXiv v2)
- Sec 2.1, eq. (2.1): min (1/N) l_CE(W^T H + b 1_N^T, Y) + (lW/2)||W||_F^2 + (lH/2)||H||_F^2 + (lb/2)||b||^2, N = sum n_k.
  Same normalisation as Zhu (N = Kn when balanced; W is d x K, transposed convention only).
- "Under d >= K", eq. (2.3): min_{W^T H = Z} lW||W||^2 + lH||H||^2 = 2 sqrt(lW lH)||Z||_*; lambda_Z := sqrt(lW lH);
  convex problem (UFM): (1/N) l_CE(Z + b1^T, Y) + lambda_Z ||Z||_* + (lb/2)||b||^2. W, H recovered from SVD of Z*.
- Theorem 3.1 (global minimiser (Z,b) of (UFM) is unique), part (c) "Balanced scenario as a special case": if n_k = N/K then
  Zbar = a(K I_K - J_K), b = 0, and
   i. if N lambda_Z >= sqrt(N/K), then a = 0;
   ii. if N lambda_Z < sqrt(N/K), then a = (1/K) log( sqrt(K)/(sqrt(N) lambda_Z) - K + 1 ).
- Conversion: N lambda_Z >= sqrt(N/K)  <=>  sqrt(N) lambda_Z >= 1/sqrt(K)  <=>  N lW lH >= 1/K  <=>  K n lW lH >= 1/K
  <=>  K^2 n lW lH >= 1.  EXACTLY P1 (same normalisation, with bias). a = 0 means Z = 0, hence W = 0, H = 0 by (2.3) / SVD map.
  Consistency check: at equality the log argument is sqrt(K) sqrt(K) - K + 1 = 1, so a = 0 continuously.
- Text after Thm 3.1: "Theorem 3.1(c) exactly recovers the existing results on the neural collapse for balanced datasets in [9, 39]"
  ([39] = Zhu et al.). No remark that Zhu's theorem lacks the a = 0 case. No error claimed in Zhu or Fang.
- Theorem 3.2(d) (two-cluster imbalance): if N lambda_Z > max{sqrt(n_A), sqrt(n_B)} then Zbar = 0.
- Dimension: d >= K throughout (no K-1).
- (a) YES, explicit threshold = P1. (b) no smallness assumption needed; both regimes characterised. (c) d >= K. (d) no.

## 2. Thrampoulidis, Kini, Vakilian, Behnia, "Imbalance Trouble: Revisiting Neural-Collapse Geometry", arXiv:2208.05512v1 (only version; NeurIPS 2022 per lead list, venue not shown on arXiv page)
- Sec 2, eq. (1): (W,H) = argmin L(W^T H) + (lambda/2)||W||_F^2 + (lambda/2)||H||_F^2, L = SUM over all n examples of CE; no bias.
  Here n = TOTAL number of examples. "We assume throughout that d >= k-1."
- Theorem 1 (UF-SVM, eq. (2)): "Suppose d >= k-1".
- Theorem 2 ("Reformulated from [41]" = Zhu): "Let lambda > 0, d > k-1"; Z_lambda = argmin L(Z) + lambda ||Z||_* (eq. (7)) unique;
  any stationary point of (1) is a strict saddle or a global minimiser with [W^T;H^T][W H] = [V;U] Lambda [V^T U^T] (eq. (8)).
- Remark 4.1 / Sec E.1: they "relax their assumption d > k to d > k-1" using 1_k^T grad L(Z) = 0 (Lemma E.1: W 1_k = 0, rank W <= k-1);
  "(In fact, Zhu et al. [41] conjecture that this relaxation is possible. We close the gap.)" This concerns Zhu's landscape theorem (Thm 3.2).
- Appendix D.1, Lemma D.3 (Large lambda behavior of (7)): "The minimizer is zero, i.e. Z_lambda = 0, if and only if lambda >= ||Zhat||_2,
  where Zhat is the SEL matrix." Proof: KKT ||grad L(0)||_2 <= lambda and grad L(0) = -(Y - (1/k)1 1^T) = -Zhat.
  "for (R,rho)-STEP imbalance the necessary and sufficient condition ... becomes lambda >= ||Zhat||_2 = sqrt(R)" (Lemma A.3 assumes n_min = 1;
  footnote 3: singular values are multiplied by sqrt(n_min) in general). Lemma A.1(iv): Zhat Zhat^T = diag(n) + ... ; balanced with m per class
  gives Zhat Zhat^T = m (I - J/k), so ||Zhat||_2 = sqrt(m).
- Conversion (balanced, m = per-class count = Zhu's n, total = k m = Zhu's N):
  divide (1) by N: (1/N) sum CE + (lambda/(2N))||W||^2 + (lambda/(2N))||H||^2, so lW = lH = lambda/N = lambda/(K n).
  Lemma D.3 + Thm 2: minimiser zero iff lambda >= sqrt(n)  <=>  lambda^2 >= n  <=>  (K n lW)^2 >= n  <=>  K^2 n^2 lW lH >= n
  <=>  K^2 n lW lH >= 1.  EXACTLY P1 (for lW = lH, no bias; Theorem 2 needs d > k-1, i.e. d >= k). Unequal lW, lH: Sec C.3 reparametrises
  with sqrt(lW lH) and beta, same nuclear-norm problem with lambda -> sqrt(lW lH)*N in my conversion (my step, not stated by them).
  Zero for (1) itself follows from Thm 2 eq. (8) with Lambda = 0 (my step; they state it for (7)).
- BUT main text Sec 4.2: "For balanced data, previous works have shown that the minimizers ... satisfy the (NC) and (ETF) properties
  (up to scaling by a constant) for every value of the regularization parameter lambda > 0 [41] ... for all lambda > 0, there exists
  scalar alpha_lambda such that a scaling (alpha W, alpha H) of any global solution ... satisfies the ETF geometry." This repeats Zhu's
  claim and is contradicted by their own Lemma D.3 for lambda >= sqrt(n). They do not connect the two.
- Lemma D.4: if lambda < 1/2 then Z_lambda linearly separates the data (sufficient condition, used for minority collapse, Sec H).
- (a) YES (appendix lemma, convex relaxation, summed loss) = P1 after conversion. (b) no smallness assumption in Thm 2.
  (c) d >= k-1 for UF-SVM; d > k-1 (= d >= k) for the regularised CE Theorem 2; relaxes Zhu's landscape d > k. (d) Not called an error;
  framed as relaxing an assumption / closing Zhu's conjecture. Fang: no error claimed.

## 3. Zhou, You, Li, Liu, Liu, Qu, Zhu, "Are All Losses Created Equal: A Neural Collapse Perspective", arXiv:2210.02192v2 (NeurIPS 2022)
- Eq. (7): (1/N) sum L(W h + b, y) + (lW/2)||W||^2 + (lH/2)||H||^2 + (lb/2)||b||^2, N = nK. Same normalisation as Zhu.
- Definition 1 (contrastive property): t* = argmin_t phi(t) + c|t| unique for any c > 0, and t* <= 0 (zero allowed).
- Theorem 1 (main text) / Theorem 3 (App. C): "K is smaller than the feature dimension d, i.e., K < d"; no condition on lambdas;
  conclusion stated as W*^T W* = ||w*||^2 K/(K-1)(I - 11^T/K) (trivially true when W* = 0, unlike Zhu's normalised form).
- App. B.1 (CE in GL): psi_CE(t) = phi_CE(t) + c|t|; "if c >= 1/K, ... the minimizer is achieved when t = 0"; "if 0 < c <= 1/K ... t* < 0".
  So the zero solution is implicit in the proof (rho* = 0 => Zbar* = 0, eq. (34)-(35)), never stated in the theorem.
- The constant c is inconsistent in the paper: Lemma 8 eq. (27) uses (K-1) sqrt(n lW lH)|rho*|; proof of Thm 3 uses K sqrt(n lW lH)|rho*|;
  Fig. 9 caption "c = -K sqrt(n lW lH)", Fig. 10 "c = K sqrt(n lW lH)". With t = sum_{j != k}(z_j - z_k) = (K-1) rho and Lemma 8's
  (K-1) sqrt(n lW lH)|rho| term, c|t| matches with c = sqrt(n lW lH); then c >= 1/K <=> K^2 n lW lH >= 1 = P1. With the figure captions'
  c = K sqrt(n lW lH) one would get K^4 n lW lH >= 1 (not P1). Proof uses critical-point conditions (Lemmas 5-7).
- (a) PARTIAL: implicit case in App. B.1, not connected to the theorem; constants inconsistent. (b) no. (c) K < d. (d) no.

## 4. Zhou, Li, Ding, You, Qu, Zhu, "On the Optimization Landscape of Neural Collapse under MSE Loss", arXiv:2203.01238v2 (ICML 2022) -- MSE
- Eq. (3): (1/(2N))||WH + b1^T - Y||_F^2 + (lW/2)||W||^2 + (lH/2)||H||^2 + (lb/2)||b||^2, N = Kn.
- Theorem 3.1: "If lW lH < 1/(NK), then (W*,H*) satisfies NC1 and NC3 ... Otherwise, if lW lH >= 1/(NK), then W* = 0, H* = 0."
  With N = Kn: lW lH >= 1/(K^2 n) <=> K^2 n lW lH >= 1. Same form as P1, for MSE.
- NC2 cases: d < K-1 (best rank-d approx.), d = K-1 (simplex ETF, independent of lb), d >= K. Discussion: "When d >= K-1, for proper
  choices of lW, lH, lb, the global configuration of the class mean H* is always a simplex ETF" and "consistent with the fact that K vectors
  in R^d cannot form a K-Simplex ETF if K > d - 1" (as printed; the d = K-1 case they prove suggests "d + 1" is meant).
- p.3: "the work of [18] only studied the setting where the feature dimension d is larger than the number of classes K, while we
  characterized ... both d < K and d >= K" ([18] = Zhu). p.6: "For the CE loss ... when d >= K recent work [18] showed that any global
  solution satisfies all three NC properties regardless of the choices of the weight decay parameters" -- repeats Zhu's claim, no caveat.

## 5. Tirer, Bruna, "Extended Unconstrained Features Model for Exploring Deep Neural Collapse", arXiv:2202.08087 (latest; ICML 2022) -- MSE
- Eq. (3)-(5): (1/(2Kn))||WH + b1^T - Y||^2 + (lW/2)||W||^2 + (lH/2)||H||^2 (+ (lb/2)||b||^2).
- Theorem 3.1 (bias-free) and Theorem 3.2 (unregularised bias): "Let d >= K and define c := K sqrt(n lH lW). If c <= 1, then any global
  minimizer ..." with ||h*||^2 = (1-c) sqrt(lW/(n lH)) (resp. (1-c)(K-1)/K sqrt(...)); "If c > 1, then (5) [resp. (14)] is minimized by
  (W*,H*) = (0,0)" [(0,0,(1/K)1_K)]. c > 1 <=> K^2 n lW lH > 1; at c = 1 the norm is 0, so zero there too. Same form as P1, for MSE.
- Sec 2-3 text: CE works (Lu-Steinerberger, Fang, Zhu) "showed that, in this case, any global minimizer has the simplex EFT structure"; no caveat.

## 6. Dang, Tran, Osher, Tran-The, Ho, Nguyen, "Neural Collapse in Deep Linear Networks: From Balanced to Imbalanced Data", arXiv:2301.00437v5 (ICML 2023)
- MSE, Theorem 3.1 (M >= 2 linear layers, eq. (4), 1/(2N)): a := K (Kn lWM ... lW1 lH1)^{1/M}; (a) if a < (M-1)^{(M-1)/M}/M^2 NC holds
  (simplex ETF if R >= K-1 with last-layer bias); (b) if a > ... only trivial global minima (0,...,0,0,(1/K)1_K); (c) equality: both.
- MSE, Theorem 4.1 (one layer, bias-free, imbalanced, eq. (5) with 1/(2N)): a := N^2 lW lH; if 1 < a/n_1 <= ... <= a/n_K then (W*,H*) = (0,0).
  Balanced: a/n = K^2 n lW lH > 1 => zero. Same form as P1 (MSE).
- CE, Appendix A, Theorem A.1 (problem (7) = (3) with CE, 1/N, lambda/2 terms, M >= 2 layers per (3)): "Assume d_k >= K-1 for all k";
  conclusion as Gram identities (W...W)(W...W)^T = lH1^M sum s^{2M}/((K-1) lWM...lW1) (I - 11^T/K) -- satisfied trivially by 0;
  no threshold, no smallness; proof (App. G) starts from critical-point equations (142)-(146) and Zhu's Lemma D.5 bound.
  Intro to App. A: "a mild assumption that all the hidden layers dimension are at least K-1 is required". Table 1 lists Zhu as
  "Consider d < K-1? No".
- (a) MSE only. (b) no. (c) YES d >= K-1 for CE (deep linear). (d) no.

## 7. Dang, Tran, Nguyen, Ho, "Neural Collapse for Cross-entropy Class-Imbalanced Learning with Unconstrained ReLU Feature Model", arXiv:2401.02058v2 (ICML 2024)
- Eq. (2): (1/N) sum CE(W h) + (lW/2)||W||^2 + (lH/2)||H||^2, s.t. H >= 0 (non-negative features), no bias.
- Theorem 4.1: "Suppose d >= K and (N/sqrt(n_k)) sqrt(lW lH) < sqrt((K-1)/K) for all k" -> NC1, orthogonal class means, etc.; after the
  theorem: "If there is any k such that (N/sqrt(n_k)) sqrt(lW lH) >= sqrt((K-1)/K), then the k-th class-mean h_k = 0".
- Balanced conversion (N = Kn): K n sqrt(lW lH)/sqrt(n) < sqrt((K-1)/K) <=> K^2 n lW lH < (K-1)/K. Different from P1 because of H >= 0
  (different model). (b) YES smallness assumption in theorem. (c) d >= K. (d) no.

## 8. Ji, Lu, Zhang, Deng, Su, "An Unconstrained Layer-Peeled Perspective on Neural Collapse", arXiv:2110.02796v2 (ICLR 2022) [HTML-extract]
- Unregularised CE (ULPM), gradient-flow analysis; "we do not have any constraint or regularization on features". No lambda threshold.
- Says Zhu's feature regularisation "is still different from weight decay regularization"; Fang's constraint "is on the entire feature
  matrix rather than individual features". Differences, not errors. No dimension condition in terms of K or K-1 found.

## 9. Yaras, Wang, Zhu, Balzano, Qu, "Neural Collapse with Normalized Features", arXiv:2209.09211 (latest; NeurIPS 2022)
- Problem (4): CE with W, H on oblique manifolds (unit norm, temperature tau). No weight decay, so no lambda threshold.
- Theorem 3.1: "Suppose ... d >= K"; lower bound log(1 + (K-1) exp(-K tau/(K-1))), equality iff NC1-NC3. No comment on Zhu's conditions.

## 10. Jiang, Zhou, Wang, Balzano, You, Zhu, "Generalized Neural Collapse for a Large Number of Classes", arXiv:2310.05351v3 [HTML-extract]
- Spherical UFM (no weight decay in main problem). Theorem 3.3: "K <= d+1: {w_k*} forms a simplex ETF"; Sec 4: "the case d >= K-1 where the
  optimal classifier (simplex ETF) has equal angles". Uses K-1 for the spherical CE model; no comment on Zhu's d >= K. No lambda threshold.

## 11. Li, Li, Wang, Qu, "Neural Collapse in Multi-label Learning with Pick-all-label Loss", arXiv:2310.15903v4 [HTML-extract]
- Objective: g(WH + b, Y) + lW||W||^2 + lH||H||^2 + lb||b||^2 (no 1/2), g averaged over N.
- Theorem 1: "assume the feature dimension is no smaller than the number of classes, i.e., d >= K-1" (wording as extracted); no condition
  on lambdas; ETF stated after normalising by 1/w* (same gap as Zhu). M = 1 reduces to multi-class CE. Benign-landscape Theorem 2 needs d > K
  and "does not hold for d = K-1". Says weight decay "prevents the norm of the linear classifier and the feature matrix goes to infinity or 0"
  (incorrect for large lambda). No zero-solution remark.
- (a) no. (b) no. (c) YES d >= K-1 for a CE-type (PAL) theorem. (d) says a prior argument "relied on Jensen's inequality and concavity of log
  function which falls short" (reference number in extract; not verified which paper).

## 12. Kothapalli, "Neural Collapse: A Review on Modelling Principles and Generalization", arXiv:2206.04041v2 (TMLR) [HTML-extract, all chunks]
- Restates Zhu's landscape result (gradient-norm condition from Zhu's Lemma C.4) and global optimality; notes m > K needed for the negative
  curvature direction. No zero solution, no threshold, no d >= K-1, no error claim on Zhu or Fang.

## 13. Sukenik, Mondelli, Lampert, "Deep Neural Collapse Is Provably Optimal for the Deep UFM", arXiv:2305.13165v1 (only version; NeurIPS 2023) [HTML-extract] -- MSE
- Deep UFM, MSE 1/(2N), lambda/2 regularisers, BINARY classification (K = 2). Theorem 3: DNC optimal if
  n lH1 lW1 ... lWL < (L-1)^{L-1}/(2^{L+1} L^{2L}); if the reverse strict inequality holds the only optimum is all zero.
  (Formally putting L = 1, with 0^0 = 1: n lW lH < 1/4 = 1/K^2, i.e. K^2 n lW lH < 1 -- outside its stated deep setting, my substitution.)
- Cites Zhu for CE without any caveat.

## 14. Garrod, Keating, "Unifying low dimensional observations in deep learning through the deep linear UFM", arXiv:2404.06106v3 [HTML-extract]
- MSE (deep linear, equal lambda): condition 0 < (K n lambda^{L+1})^{1/L} < (L-1)^{(L-1)/L}/(K L^2) (Appendix C).
- CE, Appendix B, Theorem B.2: requires "network width d >= K and regularization parameter lambda small enough that the DNC structure of
  Definition B.1 is a critical point" (smallness assumption, no explicit threshold). Says "Zhu et al. (2021) show that in the L=1 case it
  coincides with the global minimum" -- no caveat.

## 15. Ordinal / cumulative-link UFM, arXiv:2506.05801v2 [HTML-extract] (different loss)
- Theorem 4.3: "for lambda_h lambda_w >= C the trivial solution w* = 0, z* = 0 becomes the optimal solution", C = sum_q alpha_q [ (g'(b_q) -
  g'(b_{q-1})) / (g(b_q) - g(b_{q-1})) ]^2. Cites Zhou 2022, Thrampoulidis 2022, Hong-Ling 2024 without attributing thresholds to them.

## Excluded / not usable
- Wojtowytsch & E, arXiv:2012.05420 (v1 10 Dec 2020) and Graf et al., arXiv:2102.08817 (v1 17 Feb 2021, ICML 2021): predate Zhu (May 2021);
  constrained/contrastive settings; not read in depth.
- arXiv:2604.00230 (Neural Collapse Dynamics...): abstract only; empirical weight-decay phase diagram, no UFM theorem cited.
- OpenReview forum of Zhu et al. (KRODJAa6pzE): blocked by a browser-verification page; reviews not read.
- JMLR site for Hong-Ling: DNS failure; arXiv v2 read instead.
