# A proof of the Bost conjecture

[![Lean](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

**Theorem.** Let $G$ be a second countable locally compact Hausdorff group and let $A$ be a real or complex $C^\ast$-algebra with a strongly continuous action of $G$ by $\ast$-automorphisms. For every $j\in\mathbb Z$, the Bost assembly map

$$
\mu^1_{G,A}\colon K^{\mathrm{top}}_j(G,A)\longrightarrow K_j(L^1(G,A))
$$

is an isomorphism. The theorem includes nonunital and nonseparable coefficient algebras.

Consequently, the Baum–Connes assembly map with coefficients in $A$ is injective, respectively surjective, if and only if the comparison map $K_j(L^1(G,A))\to K_j(A\rtimes_r G)$ is.

[Paper](paper/bost.pdf) · [LaTeX source](paper/bost.tex) · [Zenodo](https://doi.org/10.5281/zenodo.25253121)

## Lean formalization

The Lean 4 formalization is in `lean/`. Build it from the repository root with

```
cd lean
lake exe cache get && lake build
```

[CI](.github/workflows/lean.yml) builds the project, checks the axioms of the main theorems and runs `lake comparator --config comparator.json` to compare the statements in `lean/Challenge.lean` with the proofs.

The files in `lean/OAI/` are copied from `lean/OAI/Analysis/Conductivity/` in https://github.com/openai/math (Apache License 2.0).
