# Stationary common-neighborhood properties and partition hypotheses

Lean 4 proofs for Xiang Li’s paper on stationary common neighborhoods, partition hypotheses, and the Čech cohomology of ordinals. [Paper (arXiv v3)](https://arxiv.org/html/2609.25092v3)

Under the hypotheses of Theorem 4.1, every countable coloring of pairs from $\kappa$ gives a color $i$ and a set $X\subseteq\kappa$ such that every finite $F\subseteq X$ has $\kappa$ common neighbors in $X$ in color $i$. [Proof of Theorem 4.1](StationaryPH/Extraction/General.lean#L146)

The theorem index gives the Lean declarations for the results in §§1–8. The huge-cardinal construction cited in Corollary 8.2 and the lower consistency bound in Corollary 8.5 remain open in Lean. [Theorem index](StationaryPH.lean)

## Build

From the repository root (with elan)

```sh
lake exe cache get
lake build StationaryPH StationaryPH.Square.FiniteHierarchy StationaryPH.Shioya.SetForcing
```

The Lean version is `v4.17.0-rc1`. The mathlib revision is in [lake-manifest.json](lake-manifest.json).
