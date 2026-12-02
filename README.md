# Erdős Problem #1033: Certified Lower Bounds on Triangle Degree Sums via Quadratic $K_3$-SOS Flag Algebras and Elementary Stability

[![Lean 4.31.0 & Zero-Float CI](https://github.com/lluiseriksson/erdos-1033-triangle-degree-sum/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/lluiseriksson/erdos-1033-triangle-degree-sum/actions/workflows/lean_ci.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** MIT

## Problem Statement (Erdős #1033 / Bollobás–Erdős, 1982)

Let $h(n)$ be the largest integer such that every simple graph $G$ on $n$ vertices with strictly more than $n^2/4$ edges contains a triangle $\{u,v,w\}$ with vertex degree sum $d(u) + d(v) + d(w) \ge h(n)$.

### Summary of Bounds

| Source | Bound on $\liminf h(n)/n$ or $\limsup h(n)/n$ | Method & Verification |
| :--- | :---: | :--- |
| Fan (1988) | $\ge \frac{21}{16} = 1.3125$ | Published lower bound |
| **This work ($N = 4$, Lean 4 kernel)** | **$\ge \frac{663}{500} = 1.326$** | 4-square exact rational proof, **100% end-to-end in Lean 4.31.0** ($n \ge 4.2 \times 10^7$) |
| `RealBelgian` (Aug 2026 forum) | $\gtrsim 1.4525$ | Unformalized forum report (flag algebras) |
| **This work ($N = 6$, exact rational)** | **$\ge \frac{2911}{2000} = 1.4555$** | Quadratic $K_3$-SOS Flag Algebra, AST-audited zero-float stdlib verifier (156 graphs) |
| **This work ($N = 7$, exact rational)** | **$\ge \frac{117}{80} = 1.4625$** | 4-block quadratic $K_3$-SOS Flag Algebra, AST-audited zero-float stdlib verifier (1,044 graphs; $n \ge 1.333 \times 10^{13}$) |
| **This work ($N = 7$, numerical SDP)** | $\gtrsim 1.4633$ | Unrounded Clarabel SDP feasibility (`eps = 3.61e-7`, remark only) |
| Wouter CvB (Jul 2026 forum; after `rickyc`) | $\le 1.463877226\ldots$ | Optimized butterfly blow-up (degree-7 algebraic root) |
| Erdős–Laskar (1985) | $\le 2(\sqrt{3} - 1) \approx 1.4641016$ | Complete bipartite + triangle-free internal graph (disproved as lower bound in Jun 2026) |

Our exact zero-float $N = 7$ lower bound $\frac{117}{80} = 1.4625 = \frac{21}{16} + \frac{3}{20}$ closes **99.09%** of the gap between Fan's (1988) published lower bound and Wouter CvB's butterfly upper bound (`1.463877226...`), and improves the strongest prior unformalized forum report (`~1.4525`) by $+0.0100$.

## Main Technical Contributions

1. **Elementary Finite-$n$ Degree-Sum Stability (`Erdos1033/Stability.lean`):** A 10-line, zero-Regularity-Lemma, zero-Triangle-Removal-Lemma proof that for every graph $G$ on $n$ vertices with $e(G) > n^2/4$ and ordered triangle count $T_{\mathrm{ord}}(G) \le 36 \eta^3 n^3$, deleting vertices of degree $< (\frac{1}{2} - 3\eta) n$ leaves a subgraph with $> (n')^2/4$ edges, yielding a triangle with degree sum $\ge (\frac{3}{2} - 9\eta) n$.
2. **Favorable-Sign Triangle Correction & Master Transfer Theorem (`Erdos1033/FlagTransfer.lean`):** For every $c \le 2$, subtracting the $6$ internal edges of a triangle gives $(d(u)+d(v)+d(w)-6)/(n-3) \le c - (6-3c)/(n-3) < c$, so the finite-$n$ correction on $c - D_{K_3}$ has the favorable sign. Combined with constructive $V^T V$ off-diagonal bounds (`sq_nonneg`) and stability, this gives explicit polynomial thresholds $n_0$.
3. **End-to-End Lean 4 Kernel Proof of $h(n) \ge \frac{663}{500} n$ (`Erdos1033/N4Certified.lean`):** A 4-square exact rational proof verified over all $2^6 = 64$ labeled 4-vertex graphs by `decide` (zero `native_decide`, zero `sorry`, standard axioms only), proving `erdos_1033_n4_end_to_end` for every `G : SimpleGraph V` with $|V| \ge 42{,}000{,}000$.
4. **Quadratic $K_3$-SOS Flag Algebra Certificates (`certificates/`, `verify/verify_zero_float.py`):** Multiplying $(c - D_{K_3}) \ge 0$ by constructive sums of squares of triangle-rooted flags ($R_{\sigma_4} = W_{\sigma_4}^T W_{\sigma_4} \succeq 0$ on the four 4-vertex types containing $K_3$) and projecting SOS blocks onto the exact integer orthogonal complement of $K_{n/2,n/2}$ flag vectors yields exact rational certificates for $N = 6$ ($\frac{2911}{2000} = 1.4555$) and $N = 7$ ($\frac{117}{80} = 1.4625$), verified in under 10 seconds by an independent, AST-audited zero-float pure-stdlib Python verifier.

## Reproduction

```bash
# 1. Verify exact zero-float N=6 (156 graphs) and N=7 (1,044 graphs) certificates (pure Python stdlib, 0 floats)
python3 verify/verify_zero_float.py

# 2. Build Lean 4.31.0 formalization and audit axioms (0 sorry, 0 native_decide)
lake build
lake env lean CheckAxioms.lean
```
