# Erdős–Gyárfás Balanced-Coloring Problem (#617): Cutoff $r \ge 2^{54}$

Exact rational certificate, AST-pure zero-float Python verifier, 50-digit high-precision audit, and standalone pure-`Init` Lean 4.36.0 verification of the algebraic core and certificate, supporting the written proof of:

> **Theorem.** For every integer $r \ge 2^{54}$, in every $r$-coloring of the edges of $K_{r^2+1}$, some $r+1$ vertices miss at least one color.

This lowers the power-of-two cutoff for Erdős Problem #617 (`teorth/optimizationproblems` Constant `101a`) by $64\times$ below the previous $2^{60}$ record (`[Mil2026b]`, 11 Dec 2026), with exact certified scale:
$$R \cdot S^2 = 30{,}500 \times 768{,}000^2 = 17{,}989{,}632{,}000{,}000{,}000 < 2^{54} = 18{,}014{,}398{,}509{,}481{,}984.$$

## Key Structural Sharpenings
1. **Breakpoint-free width-integral saving:** Integrating $F(z) = Kz + Q/(Kz)$ explicitly on $[u_0/K, 1/K]$ raises the width-integral saving from $1/4$ to $> 0.555$.
2. **Randomized 1-or-2 draw representative sampling:** Redrawing after a neighbor hit with optimal probability $\alpha = t / (\sigma(1-t)) \approx 0.30$ preserves $\mathrm{rej} + t\cdot\mathrm{acc} \le q_y$ while reducing $J$ from $2.01$ to $\approx 1.30$ and $b$ from $2.76$ to $\approx 1.85$ (Choice 1) and $\approx 1.82$ (Choice 2).
3. **Global $O(1/r)$ summation in normalized row charge:** Eliminates the $1/r \le x_i$ overhead ($\approx 12\%$ charge reduction).
4. **Decoupled Choice 1 / Choice 2 parameters & exact Turán-residual cancellation:** $\mathbb{E}[rH(H-1)] + \operatorname{Var}(v) < r(1+C)^2 s^2$, plus exact two-case $(\mathbb{E}[D_I] - z)^2/2$ splitting.
5. **Chebyshev–Markov decoupling & simultaneous $(V, X)$ coupling:** Decouples $|W \setminus G_0|/r \le c + \varepsilon_\delta$ from $V + X \le Z_0$ and certifies the extension union bound jointly across 16 exact rational subintervals.
6. **Exact $e_3$ elementary symmetric load bound:** $e_3(U) \ge t^2(\mathrm{load} - 2t)$, sharpening the denominator from $v(v-t)(v-2t)$ to $6t^2(\mathrm{load} - 2t)$.
7. **Adaptive auxiliary threshold & exact 3-case pricing:** $\theta_a(\omega) = \frac{1}{3} + \frac{1}{2}e_a(\omega) + q_a$ with $k_a = \frac{1}{2}$, $p_a = p_o = \frac{1}{6}$, and separate *ord–ord*, *ord–aux*, and *aux–aux* compatibility bounds.

## Independent Verification Layers

```bash
# 1. AST-pure (0,0,0) zero-float verifier (9 polynomial identities + full certificate)
python python/verify_zero_float.py

# 2. 50-digit high-precision mpmath cross-check
python python/hp_check.py

# 3. Full test suite (21/21 tests, 16 negative controls, Lean-Python constant parity)
pytest -W error -v tests/test_verify.py

# 4. Standalone pure-Init Lean 4.36.0 kernel verification (27 theorems, 0 Mathlib, 0 sorryAx, 0 Classical.choice, 0 native_decide)
cd lean && lake build && lake env lean Erdos617/AuditAxioms.lean
```

## Scope of Lean 4 Verification
The standalone pure-`Init` Lean 4.36.0 library (`lean/Erdos617/`) formally verifies all 15 universal integer/combinatorial identities and inequalities (`PolyIdentities.lean`), 4 inductive combinatorial theorems (`Combinatorics.lean`, including the independent transversal recurrence and arbitrary-list double-counting contradiction), and all 8 modular certificate theorems (`Certificate.lean`, certifying every scalar/subinterval inequality and $R S^2 \le 2^{54}$ inside the Lean kernel via `decide`, with `#print axioms` $\subseteq \{\text{propext}, \text{Quot.sound}\}$). The graph-theoretic reductions, Graf–Harris–Haxell Theorem 7, and probabilistic expectation/Markov/Chebyshev steps are written proofs in `paper/main.pdf` and are **not** formalized.

## Formal status relative to prior cutoffs
The leaderboard entries are all self-hosted and not yet independently replayed or reviewed. Among them, Iqbal's $2^{112}$ cutoff is proved **end to end** in standalone zero-import Lean 4.36.0, and it remains the strongest *formally verified* cutoff we know of. Milo's $2^{60}$ cutoff and this $2^{54}$ cutoff rest on written graph and probability arguments; only their numerical certificates (and, here, the algebraic core) are machine-checked. The range $3 \le r < 2^{54}$ remains open apart from the fixed cases $r \le 12$ listed on the leaderboard.

## Changelog
- **v1.0.4** (12 Dec 2026): Cosmetic corrections from blind review: Table 2 Choice 1 margin is $> 8.6\times 10^{-5}$ (was misstated as $> 1.1\times 10^{-4}$), and $b \approx 1.85$ / $1.82$ for Choice 1 / Choice 2 (was $\approx 1.83$). No change to the certificate.
- **v1.0.3** (12 Dec 2026): Case 2 of Theorem 3.1 now writes out explicitly the lower-tail absorption of the $Kz$ term. The heuristic Remark 9.2 is rewritten as a labeled conjectural envelope; the unsupported $\approx 53.84$ figure and the garbled extremal construction are removed. The title drops "Sharp". The "first pure-Init Lean" claim is withdrawn, and the formal status of prior cutoffs (including Iqbal's end-to-end Lean proof) is corrected. The Iqbal and Milo references are pinned.

## Attribution
Builds on Erdős & Gyárfás (1999), Füredi (2015), Graf–Harris–Haxell (2019), Sneiderman & GPT-6.2 Astra (`cutoff-2026-11-27`, $2^{143}$), Iqbal (`erdos617_cutoff112`, $2^{112}$, end-to-end Lean), and Milo (`milo417/optimizationproblems-certificates/c101a`, $2^{60}$).
