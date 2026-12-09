# Fang–He–Long–Su (arXiv 2101.12699 / PNAS 118(43) e2103091118): version audit of the Thm 1 proof

Date of check: 2026-12-09. Read-only; no compilation, no numerics.

## Sources opened

- arXiv abs page https://arxiv.org/abs/2101.12699: v1 29 Jan 2021 (241 KB), v2 15 Feb 2021 (232 KB), v3 8 Sep 2021 (517 KB, current). Comment on the page: "Accepted at ... PNAS; Changed the title". Related DOI 10.1073/pnas.2103091118.
- TeX sources from https://arxiv.org/e-print/2101.12699v{1,2,3}, unpacked locally
  (one directory per version; read only; nothing executed; not distributed).
- The local copy of the arXiv TeX source used for the formalization is byte-identical (cmp) to v3 in all of
  01–08-*.tex and PNAS-main.tex. So **local = v3**. v3's PNAS-main.tex has `\appendix \input{07-proofs} \input{08-additional}` (line 206–208).
- PMC: https://pmc.ncbi.nlm.nih.gov/articles/PMC8639364/ (published main text, no SI files hosted there; the only SI link is pnas.org/lookup/suppl/doi:10.1073/pnas.2103091118/-/DCSupplemental).
- Europe PMC REST fullTextXML for PMC8639364 (published main text as JATS XML; footnote fn11 read there).
- Europe PMC REST supplementaryFiles for PMC8639364: first try returned a truncated zip whose only visible member name was `pnas.202103091fig02.gif` (a main-text figure); a retry returned HTTP 500. SI PDF not obtained.
- pnas.org: https://www.pnas.org/doi/10.1073/pnas.2103091118 and the DCSupplemental link both returned HTTP 403 to WebFetch; curl could not resolve www.pnas.org. Not retried further.
- PubMed efetch PMID 34675075: no CommentsCorrections element (no linked erratum); publication types only Journal Article / Research Support.
- Crossref api.crossref.org/works/10.1073/pnas.2103091118: "relation": {} ; works?filter=updates:10.1073/pnas.2103091118 → total-results 0 (no registered correction/update).
- Related papers (TeX sources via arXiv e-print, unpacked locally):
  - 2105.02375 (Zhu, Ding, Zhou, Li, You, Sulam, Qu, NeurIPS 2021, "A geometric analysis of neural collapse with unconstrained features"), Appendix/thm_global.tex.
  - 2110.02796 (Ji, Lu, Zhang, Deng, Su, ICLR 2022, ULPM), nc.tex.
  - 2605.12756v1 (Du, He, Su 2026, "Uncovering Symmetry Transfer in LLMs via Layer-Peeled Optimization"), main.tex.
- Web searches (no personal data): correction/erratum for the PNAS paper; "pnas.2103091118.sapp.pdf"; layer-peeled + Jensen + K-1 + typo/error; par.nsf.gov copy. None found a correction or a note on the slip.

## Hand derivation (v3 = local, 07-proofs.tex lines 11–78)

Notation in the proof: z(k) are the exponentiated logits (z(k') = exp(h·w_k')); Jensen weights
α = C_a/(C_a+C_b) on the true class, C_c = C_b/((C_a+C_b)(K-1)) on each other class (line 11, 18).
C_d := α log(1/α) + (C_b/(C_a+C_b)) log(1/C_c) (line 29). No other definition rescales C_b by K-1.

Jensen equality (line 57): (C_a+C_b) z(k)/C_a = z(k')/C_c, i.e.
  z(k)/z(k') = C_a/((C_a+C_b) C_c) = C_a(K-1)/C_b, so gap = log(C_a(K-1)/C_b) (line 63, matches).

Printed choice (line 29): C_a = e^s, C_b = e^{-s/(K-1)}, s = sqrt(E_H E_W).
  log(C_a(K-1)/C_b) = s + s/(K-1) + log(K-1) = T + log(K-1), with T := (K/(K-1)) s.
At the collapsed configuration (Lemma "to ETF", line 119–121): h_k·w_k = s, h_k·w_k' = -s/(K-1), gap = T.
→ mismatch log(K-1); Jensen is strict at the claimed minimizer when K ≥ 3. **F1 confirmed.**

Printed L_0 in closed form. Let q := C_b/(C_a+C_b) = e^{-T}/(1+e^{-T}) (since C_b/C_a = e^{-T}), p := 1-q.
  C_d = -p log p + q log((C_a+C_b)(K-1)/C_b) = -p log p - q log q + q log(K-1).
  -log p = log(1+e^{-T}), -log q = T + log(1+e^{-T}) ⇒ -p log p - q log q = log(1+e^{-T}) + qT.
  L_0 = -qT + C_d = **log(1+e^{-T}) + (e^{-T}/(1+e^{-T})) log(K-1)**.
True value at the ETF point: log(1+(K-1)e^{-T}) = log(1+e^{-T}) + log(p·1 + q·(K-1))
  ≥ log(1+e^{-T}) + q log(K-1) = L_0 (concavity of log), strict iff K-1 ≠ 1.
So printed L_0 is a valid lower bound (Jensen holds for any C_a, C_b > 0) but strictly below the value at the ETF point for K ≥ 3; the sentence "L_0 is the global minimum" (line 78) fails as printed. For K = 2: log(K-1) = 0, L_0 = log(1+e^{-T}) = true value; proof correct as printed.

Repair: C_b = (K-1)e^{-s/(K-1)} ⇒ C_a(K-1)/C_b = e^T (gap matches); q' = (K-1)e^{-T}/(1+(K-1)e^{-T}),
  Λ := log(1+(K-1)e^{-T}); -log p' = Λ, -log q' = Λ + T - log(K-1);
  L_0 = -q'T + [Λ + q'(T - log(K-1))] + q' log(K-1) = Λ. ✔

## Per-version findings (balanced cross-entropy theorem)

| version | C_a | C_b | equality condition printed | lowerboundff | F1 |
|---|---|---|---|---|---|
| v1 (07-proofs.tex l.18, 41, 48) | exp(√(E_H E_W)) | exp(-√(E_H E_W)/(K-1)) | h_{k,i}w_k = h_{k',i}w_{k'} + log(C_b/C_a) | "≥ **+**C_b/(C_a+C_b)·K√(E_H E_W)/(K-1) + C_d" (sign missing) | present (plus extra slips: sign in L_0; equality condition has wrong indices and log(C_b/C_a)) |
| v2 (l.20, 43, 50) | same | same | same as v1 | same as v1 (+ sign) | present (same as v1) |
| v3 = local (l.29, 52, 63) | same | same | h_{k,i}w_k = h_{k,i}w_{k'} + log(C_a(K-1)/C_b) | "≥ **−**C_b/(C_a+C_b)·K√(E_H E_W)/(K-1) + C_d" | present (sign and equality condition fixed between v2 and v3; constants not) |
| PNAS SI | not accessible (403 / no PMC copy) | — | — | — | unknown |

v1 → v2 differences in 07-proofs.tex are wording only in this proof (diff read).

## Other balanced proofs in the same SI (v3)

- Contrastive theorem (l.267–319): C_a = exp(√(E_H E_W)), C_b = **(K-1)** exp(-√(E_H E_W)) (l.270). Equality condition E_{k,i,k}/(C_a(K-1)) = E_{k,i,k'}/C_b (l.302), so E ratio = C_a(K-1)/C_b = exp(2√(E_H E_W)). Note the contrastive problem (03-balanced l.133–138) has only E_H and τ, no E_W; the lower bound (l.296) is −C_bKE_H/((C_a+C_b)(K-1)τ) + C_d + log n. The text shows E_W in the constants of a problem without E_W, and the equality check line l.310 drops τ. (Only reporting; no further claim.)
- In v1/v2 the contrastive proof used C_b = exp(-√(E_H E_W)/(K-1)) (v1 l.158) and equality E_{k,i,k}/C_a = E_{k,i,k'}/C_b (v1 l.188). So v3 added the factor (K-1) in the contrastive proof and in its equality condition, but not in the cross-entropy proof.
- General softmax-loss theorem (l.331–418): no C_a/C_b; uses Jensen for g_2, the bound S(z)(k) ≤ 1/(1+(K-1)exp(mean other − own)) (l.348–349) and L(t) (l.367) with exp((K/(K-1))√(N̄/(N̄−t))√(E_H E_W) − log(K−1)); at t=0, L(0)/N = e^T/(e^T+K−1) = 1/(1+(K−1)e^{−T}), the softmax probability at the ETF point, so this proof carries the (K−1) correctly. Equality condition gap = log(C'(K−1)/(1−C')) (l.407). Typo: l.373 writes S(z_{k,i})(i) for (k).
- K = 2 lemma (l.193–236): C_c = C_b/(C_a+C_b), C_b = 1/C_a; K−1 = 1 so no issue of this kind.

## Later literature

- No PNAS correction: PubMed record has no erratum link; Crossref shows no update relation; PMC page shows no notice. (pnas.org itself not reachable.)
- Zhu et al. 2105.02375, Appendix/thm_global.tex, Lemma lem:lce-lower-bound: re-derive the same Jensen-type CE lower bound (regularized UFM with bias) and the equality requires c_1 = [(K−1) exp((Σz − Kz_k)/(K−1))]^{-1}, i.e. the (K−1) factor is included. Their c_1 corresponds to Fang's C_a/C_b; correct choice ⇒ C_b/C_a = (K−1)e^{−T}. They cite Fang only as "Similar to the proofs in [lu2020neural, fang2021layer]" (thm_global.tex l.28); they do not mention a slip.
- Du–He–Su 2605.12756v1, main.tex l.493–512: Jensen with auxiliary weights α "to be determined later", equality when exp(z_k)/α_k constant (l.781), i.e. α = softmax; no mention of the Fang constants.
- Ji et al. 2110.02796 (ULPM): cites Fang (nc.tex l.146, 550); no Jensen re-derivation, no mention of a slip.
- No blog/thesis/note found pointing out the slip.

## F2 (Definition 1 footnote)

Wording identical in v1 (01-intro.tex l.170–173), v2 (l.173–175), v3 (l.179–181) and the published PNAS main text (PMC JATS fn11 "§"): "To be complete, we only require p ≥ K−1. When p = K−1, we can choose P such that [Pᵀ, 1_K] is an orthogonal matrix." Definition still says P ∈ R^{p×K} (p ≥ K), PᵀP = I_K in all four. Unchanged. Reading literally: for p = K−1, PᵀP (K×K, rank ≤ K−1) cannot be I_K; also [Pᵀ, 1_K] has a column of norm √K, so it cannot be orthogonal unless 1_K is normalised to 1_K/√K. Zhu et al. (basics.tex l.21) repeat the d ≥ K, PᵀP = I_K definition without the footnote.

## Addendum (2026-12-09, written by the formalizer): the published PNAS SI Appendix was read

The published PNAS SI Appendix `pnas.2103091118.sapp.pdf` (23 pages) was obtained from the publisher (not distributed here). Pages 1-3 and 5-6 were read:
- p. 2, "A.1. Proofs of Theorem 1 and Proposition 2", proof of Theorem 1: `C_c = C_b/((C_a+C_b)(K-1))`; "we set `C_a := exp(sqrt(E_H E_W))` and
  `C_b := exp(-sqrt(E_H E_W)/(K-1))`". Same constants as arXiv v1-v3, no factor K-1.
- p. 3, line 25: equality condition `h_{k,i} w_k = h_{k,i} w_{k'} + log(C_a (K-1)/C_b)`; lines 31-32: `L_0` is called the global minimum of Eq. (7).
  The lemma labelled `lemma: to ETF` is Lemma 1 there (p. 3, line 33).
- p. 6, "A.2. Proofs of Theorems 3 and 4", proof of Theorem 3 (contrastive): `C_a := exp(sqrt(E_H E_W))`, `C_b := (K-1) exp(-sqrt(E_H E_W))`,
  `C_c := C_b/((C_a+C_b)(K-1))`. The factor K-1 is present here.
Verdict: F1 is PRESENT in the published SI, unchanged from arXiv v3.
