# Upper bounds for multicolour Ramsey numbers of K(2,t) and K(3,t)

Alexander J. D. Russell · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · [Paper I](https://doi.org/10.5281/zenodo.25671469) · [Paper II](https://doi.org/10.5281/zenodo.25671471) · [Lean 4.33.1 release](https://github.com/AlexxRussell/erdos-558-bipartite-ramsey/tree/v1.0.0)

Colour the edges of a complete graph with $k$ colours. $R_k(G)$ is the least number of vertices that forces a copy of $G$ in one colour. For $K_{2,t}$ and $K_{3,t}$ the [six statements](Challenge.lean) give the following upper bounds.

| Graph | Range | Bound on $R_k$ |
| --- | --- | --- |
| $K_{2,t}$ | $t\ge3$, $k\ge2$ | $(t-1)k^2+k+1-\left\lfloor\sqrt{k/(16(t-1))}\right\rfloor$ |
| $K_{2,t}$ | $t\ge4$ and $k\ge2$ even | $(t-1)k^2+k+1-\left\lfloor\dfrac{\sqrt{4(t-1)k+1}-1}{2(t-1)}\right\rfloor$ |
| $K_{2,t}$ | $t\ge4$ and $k\ge2$ even | $(t-1)k^2+k+1-\left\lfloor\sqrt[3]{k^2/(9(t-1))}\right\rfloor$ |
| $K_{3,t}$ | $t\ge3$, $k\ge2$ | $2+\lfloor k^2\rho+k\rfloor\le(t-2)k^3+3k^2+1$ |
| $K_{3,3}$ | $k\ge3$ | $k^3+3k^2$ |

Here $\rho$ is the larger root of $x^2-((t-2)k+3)x+t$. Each theorem also proves that a forcing number of vertices exists, so the infimum in the statement is the Ramsey number.

## Proofs

A colouring without the forbidden graph has a colour class with many edges. Counting common neighbours of pairs, or of triples for $K_{3,t}$, limits how many edges that class can have.

- [MainCompletion](BipartiteProofs/MainCompletion.lean) uses vertex completion and works for both parities of $k$.
- [MainTheoremA2](BipartiteProofs/MainTheoremA2.lean) covers every even $k\ge2$ and even $t\ge4$.
- [MainTwoThirds](BipartiteProofs/MainTwoThirds.lean) uses the variance of signed two-path counts and gives the cube-root saving.
- [MainK3t](BipartiteProofs/MainK3t.lean) uses a cubic majorant with a root at $\rho$.

## Scope

[Erdős Problem 558](https://www.erdosproblems.com/558) asks for $R_k(K_{s,t})$ in general and remains open. The papers contain further results that are proved there and not in Lean, including the all-parity saving of order $k^{4/7}$, the asymptotic constants and the norm-colour obstructions.

## Verification

[Challenge.lean](Challenge.lean) states the results independently of the [proof library](BipartiteProofs.lean). [Solution.lean](Solution.lean) supplies the proofs and prints their axiom dependencies. Only the Challenge contains placeholders. The [comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Elan, Git and bubblewrap on Linux, run the following commands at the repository root. The toolchain and manifest pin Lean and Mathlib to 4.37.1.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The [GitHub Actions workflow](.github/workflows/palomar.yml) runs Palomar's full mechanical preflight on pushes to `palomar`. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The [MIT licence](LICENSE) applies to my Lean code. The original paper retains its own licence.
