# Zhu et al., "A Geometric Analysis of Neural Collapse with Unconstrained Features" — version check (2026-12-09)

## Sources opened
| Source | URL / file | Status |
|---|---|---|
| arXiv abs | https://arxiv.org/abs/2105.02375 | OK. Submission history lists ONLY v1 (6 May 2021, 2,322 KB). No journal-ref. |
| arXiv v2 | https://arxiv.org/abs/2105.02375v2 | HTTP 404 (no v2 exists) |
| arXiv v1 e-print | https://arxiv.org/e-print/2105.02375v1 (downloaded locally) | OK. md5 230917dc2d24634e1db3484a54aefa22, 2,378,132 bytes = IDENTICAL to the local copy of the arXiv source used for the formalization |
| arXiv PDF (current) | https://arxiv.org/pdf/2105.02375 (downloaded locally) | OK; this is v1 (only version). Not re-read in full, source identical to local TeX. |
| NeurIPS 2021 abstract page | https://proceedings.neurips.cc/paper/2021/hash/f92586a25bb3145facd64ab20fd554ff-Abstract.html | OK; links Paper, Supplemental, "Reviews And Public Comment" -> openreview.net/forum?id=KRODJAa6pzE |
| NeurIPS 2021 main paper | ...-Paper.pdf (downloaded locally) | OK, read pp. 4-6 |
| NeurIPS 2021 supplement | ...-Supplemental.pdf (downloaded locally) | OK, read supp pp. 16-17 and 22-26 (printed page numbers) |
| NSF PAR copy | https://par.nsf.gov/servlets/purl/10333701 (downloaded locally) | OK; p.5 identical in content to NeurIPS p.5 (Thm 3.1 with d >= K-1) |
| OpenReview forum | https://openreview.net/forum?id=KRODJAa6pzE ; api.openreview.net ; api2.openreview.net | COULD NOT ACCESS: DNS resolution failure (getaddrinfo ENOTFOUND) from WebFetch and curl; web search did not index the reviews |
| GitHub repo | https://github.com/tding1/Neural-Collapse (README via WebFetch) | OK; no erratum, no corrected version, links only arXiv abs. raw.githubusercontent.com DNS failed. |

## arXiv v1 (= our local source)
- Main Thm 3.1, Sections/main_results.tex l.16-27: hypothesis `d \ge K`, balanced n. No condition on lambdas in the theorem; problem.tex l.45: lambda_W, lambda_H, lambda_b > 0. Conclusion: "either b*=0 or lambda_b=0"; M := (1/w*) U W*^T for any orthogonal U, M^T M = K/(K-1)(I - 11^T/K). No smallness condition.
- Remark main_results.tex l.42: "d >= K is necessary ... K vectors in R^d cannot form a K-Simplex ETF if K>d".
- Appendix restatement Thm (thm-global-minima-app), Appendix/thm_global.tex l.5-23: hypothesis `d > K`; identity written (1/||w*||^2) W*^T W* = K/(K-1)(I_K - ...)  (W^T W is d x d; mismatch present).
- Proof thm_global.tex l.38: "||W||_F^2 = rho, and thus ||H||_F^2 = (lambda_H/lambda_W) rho" (inverted vs Lemma critical-balance l.100, rho = (lambda_H/lambda_W)||H||^2; xi on l.49 uses lambda_W rho, consistent with ||H||^2 = (lambda_W/lambda_H) rho). Condition (d) l.58 correctly uses W W^T.
- End of proof l.61-76: "only need to show rho must be finite"; rho->0 gives xi->log K; rho->inf gives xi->inf; "achieves its minimum at a finite rho". Figure caption l.72: plot of xi for n=100, different K, lambda_W, lambda_H. Nothing says the minimiser may be rho=0 / W=H=0.
- Commented-out author note l.52 (not in PDF) discusses whether bias should be regularised; not published text.

## NeurIPS 2021 proceedings (main + supplement)
- Eq. (3), p.4: "lambda_W, lambda_H, lambda_b > 0 are the penalty parameters".
- Thm 3.1, p.5: "Assume that the feature dimension d is no smaller than the number of classes K, i.e. d >= K-1" (wording still says "no smaller than K", formula says K-1); balanced n. Conclusion unchanged except "up to some scaling" (rotation U dropped): M := (1/w*) W*^T, M^T M = K/(K-1)(I_K - 11^T/K) (eq. 5). Still "either b*=0 or lambda_b=0". No smallness condition on lambdas.
- Remark p.5: "The requirement that d >= K-1 is necessary for Theorem 3.1 to hold, simply because K vectors in R^d cannot form a K-Simplex ETF if K > d+1."
- Thm 3.2 p.6 keeps d > K.
- Supplement Thm D.1, p.22: "Assume that the feature dimension d is larger than the number of classes K, i.e., d >= K-1"; identity still (1/||w*||^2) W*^T W* = K/(K-1)(I_K - ...) — WᵀW mismatch STILL PRESENT. Same "either b*=0 or lambda_b=0".
- Proof D.1 p.22: same "||H||_F^2 = (lambda_H/lambda_W) rho" slip. Lemma D.4 p.25 uses W W^T (correct).
- End of proof p.23: identical argument "only need to show rho finite ... achieves its minimum at a finite rho (see Figure 11)". Figure 11 caption: "Plot of xi(rho; lambda_W, lambda_H) in terms of rho for n = 100 and different K, lambda_W, lambda_H." Plotted cases K in {10,20}, lambda in {0.001,0.002}: K^2 n lambda_W lambda_H <= 0.04, all inside the non-zero regime. No mention of the zero solution.

## Verdicts
- Z1 (zero minimiser for K^2 n lambda_W lambda_H >= 1; ETF normalisation undefined): STILL PRESENT in v1 and NeurIPS (main p.5 Thm 3.1; supp Thm D.1 p.22, end of proof p.23, Fig. 11). OpenReview not accessible.
- Z2 (d >= K necessary): CORRECTED in NeurIPS 2021 version (Thm 3.1 hypothesis d >= K-1 and remark "K > d+1", main p.5; also NSF PAR copy p.5). Present only in arXiv v1.
- Z3 (appendix d > K and W^T W): hypothesis CORRECTED to d >= K-1 in NeurIPS supp Thm D.1 p.22 (text still says "larger than"); W^T W vs K x K mismatch STILL PRESENT in all versions read.
- Z4 (lambda_b > 0 vs "either b*=0 or lambda_b=0"): STILL PRESENT in v1 (problem.tex l.45, main_results.tex l.24) and NeurIPS (eq. 3 p.4; Thm 3.1 p.5; Thm D.1 p.22).

## Hand check of Z1 (from the paper's formulas)
On collapsed configurations W W^T = rho/(K-1)(I - 11^T/K) (Lemma D.4), h_{k,i} = s w^k with s = sqrt(lambda_W/(lambda_H n)): logit margin z_k - z_j = s[(rho/K) + rho/(K(K-1))] = s rho/(K-1), so CE = log(1 + (K-1) exp(-a rho)), a = s/(K-1). Regulariser: (lambda_W/2) rho + (lambda_H/2)(lambda_W/lambda_H) rho = lambda_W rho. So
  xi(rho) = log(1 + (K-1) e^{-a rho}) + lambda_W rho.
  xi'(rho) = lambda_W - (K-1) a e^{-a rho} / (1 + (K-1) e^{-a rho}),
  xi'(0)   = lambda_W - (K-1)a/K = lambda_W - (1/K) sqrt(lambda_W/(lambda_H n)).
  xi''(rho) = (K-1) a^2 e^{-a rho} / (1 + (K-1)e^{-a rho})^2 > 0, so xi is strictly convex on [0, inf).
Hence argmin over rho >= 0 is rho = 0 iff xi'(0) >= 0 iff lambda_W >= (1/K) sqrt(lambda_W/(lambda_H n)) iff K^2 lambda_W^2 >= lambda_W/(lambda_H n) iff K^2 n lambda_W lambda_H >= 1. For K^2 n lambda_W lambda_H < 1, xi'(0) < 0 and the unique minimiser is rho* > 0. Agrees with the threshold K^2 n lambda_W lambda_H < 1 (equivalently K sqrt(n lambda_W lambda_H) < 1). The paper's own end-of-proof only states "minimum at a finite rho", which includes rho = 0.
