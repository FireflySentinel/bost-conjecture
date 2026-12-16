# The Bost conjecture for discrete groups

[![Lean](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/bost-conjecture/actions/workflows/lean.yml)

Qiyuan (Alex) Gu

**Theorem.** Let $G$ be a discrete group and $A$ a real or complex $G$-$C^*$-algebra. The orbit-category Bost assembly map $H_j^G(\underline{E}G;\mathbf K_A)\to K_j(A\rtimes_{\ell^1}G)$ is an isomorphism for every $j\in\mathbb Z$. For countable $G$, the analytic Bost assembly map is also an isomorphism.

Consequently, the Baum–Connes assembly map with coefficients is injective, respectively surjective, if and only if the comparison map $K_j(A\rtimes_{\ell^1}G)\to K_j(A\rtimes_r G)$ is.

Paper: [`paper/bost.pdf`](paper/bost.pdf) (LaTeX source in `paper/`). Zenodo: [10.5281/zenodo.25253121](https://doi.org/10.5281/zenodo.25253121) (all versions).

## Lean formalization

The Lean 4 formalization is in `lean/`. To build it:

```
cd lean
lake exe cache get && lake build
```

`lean/Challenge.lean` states the main results over Mathlib alone. `Bost.bost` proves the scalar case $A=\mathbb R,\mathbb C$ in every integer degree.

The files in `lean/OAI/` are copied from `lean/OAI/Analysis/Conductivity/` in https://github.com/openai/math (Apache License 2.0).
