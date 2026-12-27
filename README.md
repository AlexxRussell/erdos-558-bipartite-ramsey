# Multicolor Complete Bipartite Ramsey Numbers (Erdos Problem #558, Parts I and II)

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0

- **Part I ($K_{2,t}$) Zenodo DOI:** [10.5281/zenodo.25671469](https://doi.org/10.5281/zenodo.25671469)
- **Part II ($K_{3,t}$) Zenodo DOI:** [10.5281/zenodo.25671471](https://doi.org/10.5281/zenodo.25671471)

[Part I: $K_{2,t}$ (PDF)](paper/erdos558_part1_k2t.pdf) · [Part I LaTeX](paper/erdos558_part1_k2t.tex) · [Part II: $K_{3,t}$ (PDF)](paper/erdos558_part2_k3t.pdf) · [Part II LaTeX](paper/erdos558_part2_k3t.tex) · [Part I metadata](ZENODO_METADATA_PART1.json) · [Part II metadata](ZENODO_METADATA_PART2.json)

## Overview and Honest Scope

Erdos Problem #558 asks to determine the multicolor Ramsey number $R_k(K_{s,t})$ for complete bipartite graphs $K_{s,t}$. The full conjecture for general $s \ge 4$ remains open (blocked by the Zarankiewicz problem for $K_{4,4}$ and higher). These two companion papers establish new quantitative upper bounds and structural obstructions for the $s = 2$ ($K_{2,t}$) and $s = 3$ ($K_{3,t}$) regimes, backed by 34 unmodified stock Lean `4.33.1` modules.

### Part I: Sublinear Improvements Beyond $\sqrt{k}$ for Multicolor $K_{2,t}$ Ramsey Numbers
- Breaks the $\sqrt{k}$ barrier for every fixed $t \ge 3$, establishing explicit sublinear savings of order $k^{4/7}$ for all parities and $k^{2/3}$ when $t$ and $k$ are even (verified in stock Lean `4.33.1` in `lean_twothirds/`).
- Establishes an all-parity vertex-completion bound $R_k(K_{2,t}) \le (t - 1)k^2 + k + 1 - \lfloor \sqrt{k / (16(t - 1))} \rfloor$ for all $t \ge 3, k \ge 2$ (`lean_completion/`), an all-parity $(1 - o(1))\sqrt{k/c}$ bound including odd-$k$ $C_4$, and a zero-exception even-$t$, even-$k$ theorem (`lean_a2/`).
- Improves small-$k$ bounds for $K_{2,3}$, $K_{2,4}$, and $K_{2,5}$, and records exact single-graph witnesses.

### Part II: Second-Order Upper Bounds and Norm-Color Obstructions for Multicolor $K_{3,t}$ Ramsey Numbers
- Proves the explicit finite upper bound $R_k(K_{3,t}) \le 2 + \lfloor k^2 \rho + k \rfloor \le (t - 2)k^3 + 3k^2 + 1$ for every $t \ge 3$ and $k \ge 2$, and $R_k(K_{3,3}) \le k^3 + 3k^2$ for all $k \ge 3$ (verified in stock Lean `4.33.1` in `lean_k3t/`), lowering the second-order coefficient to $3k^2$ independent of $t - 2$.
- Gives the corresponding Zarankiewicz extremal corollary, a strict extra linear saving for large $k$, and norm-color merging obstructions in odd and even characteristic.

## Formal Verification (Stock Lean 4.33.1)

All four Lean suites (34 modules total across `lean_a2/`, `lean_completion/`, `lean_twothirds/`, and `lean_k3t/`) were verified from scratch in unmodified stock Lean `4.33.1` (`-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, verbatim match to the upstream `FormalConjectures/ErdosProblems/558.lean` `IsLeast` predicate, transitive `leanchecker --fresh` replay), depending strictly on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Acknowledgements and Use of Automated Tools

The author directed the problem formulation, proof strategy, literature checks, and verification pipeline and takes full responsibility for all mathematical arguments, formal statements, citations, and conclusions. Automated tools, including language models, were used to assist with proof search, algebraic and finite-field verification, drafting, and Lean 4 formalization. No step of the machine-checked theorems relies on trusting AI-generated text, as those proofs are independently verified from scratch by the unmodified Lean 4.33.1 kernel using only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## License

Dual license: CC-BY-4.0 for both manuscripts and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean 4 formalization source files.
