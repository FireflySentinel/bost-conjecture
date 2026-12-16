# The Bost conjecture for discrete groups

[![Lean](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

**Theorem.** Let $G$ be a discrete group and let $\mathbb F$ be $\mathbb R$ or $\mathbb C$. The assembly map $H^G_n(\underline{E}G;\mathbf K)\to K_n(\ell^1(G;\mathbb F))$ is an isomorphism for every $n\in\mathbb Z$.

As a consequence, the Baum–Connes assembly map of $G$ is injective, respectively surjective, if and only if the map $K_\ast(\ell^1(G))\to K_\ast(C^\ast_r(G))$ is, and the canonical trace of every idempotent matrix over $\ell^1(G)$ is rational.

Paper: [`paper/bost.pdf`](paper/bost.pdf) (LaTeX source in `paper/`). Zenodo: [10.5281/zenodo.25253121](https://doi.org/10.5281/zenodo.25253121) (all versions).

## Lean formalization

The Lean 4 formalization is in `lean/`. To build it:

```
cd lean
lake exe cache get && lake build
```

`lean/Challenge.lean` states the main results over Mathlib alone. `Bost.bost` is the theorem above.

The files in `lean/OAI/` are copied from `lean/OAI/Analysis/Conductivity/` in https://github.com/openai/math (Apache License 2.0).
