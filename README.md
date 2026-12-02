# Stationary common-neighborhood properties and partition hypotheses

Xiang Li · [Paper (arXiv v3)](https://arxiv.org/html/2609.25092v3) · [Theorem statements in Lean](THEOREMS.md)

**Theorem 4.1.** Let $`\kappa`$ be a regular uncountable cardinal. Let $`I`$ be a proper uniform $`\kappa`$-complete ideal on $`\kappa`$. Suppose $`(I^+,\subseteq)`$ has a countably closed dense subset. For every $`c:[\kappa]^2\to\omega`$, there are $`i<\omega`$ and $`X\subseteq\kappa`$ of size $`\kappa`$ with

```math
\forall F\in[X]^{<\omega},\ |\Gamma_i^X(F)|=\kappa.
```

Here $`\Gamma_i^X(F)`$ is the set of common neighbors of $`F`$ in $`X`$ in color $`i`$. If $`I`$ is normal, choose $`X,i`$ with $`\Gamma_i^X(F)\in I^+`$ for every finite $`F\subseteq X`$. [Normal ideal](StationaryPH/Extraction/Normal.lean#L68) · [General ideal](StationaryPH/Extraction/General.lean#L146) · [Theorem 4.1](StationaryPH/Extraction/FinsetColoring.lean#L8)

## Build

Lean `v4.17.0-rc1`. [mathlib revision](lake-manifest.json)

```sh
lake exe cache get
lake build StationaryPH StationaryPH.Square.FiniteHierarchy StationaryPH.Shioya.SetForcing
```
