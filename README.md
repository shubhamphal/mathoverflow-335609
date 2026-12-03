# Counterexamples to a Homological Characterisation of Representation-Directed Algebras (MathOverflow 335609)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
**License:** Apache-2.0
**Toolchain:** `leanprover/lean4:v4.35.0-rc2` with Mathlib `v4.35.0-rc2`

## Overview

This repository contains a self-contained, universe-polymorphic, axiom-clean Lean 4 formalization and companion AMS LaTeX paper (`paper/mathoverflow_335609.tex`, `paper/mathoverflow_335609.pdf`) resolving [MathOverflow question 335609](https://mathoverflow.net/questions/335609) (*Characterisation of representation-directed algebras*, posed by [Mare](https://mathoverflow.net/users/61949/mare) on July 6, 2019) in the **negative** over every field $K$, including both its strengthened connected representation-finite formulation and its strictly triangular (acyclic-quiver) variant:

1. **Infinite cyclic Nakayama Auslander family** (`Mathoverflow335609.exists_nakayama_counterexample_family`): For every field `K : Type u` and every integer $m \ge 2$, the connected cyclic Nakayama algebra $A_m(K)$ on $2m$ vertices with alternating Kupisch series $[2, 3, \dots, 2, 3]$ has dimension $5m$ and exact indecomposable count $5m$; every indecomposable left module in `ModuleCat.{u} A` (without assuming finite-dimensionality a priori) is finite-dimensional over $K$, has scalar endomorphism ring $\mathrm{End}_A(M) = K \cdot \mathrm{id}_M$, satisfies $\mathrm{Ext}_A^i(M, M) = 0$ for all $i > 0$, and has projective dimension at most $2$, yet $\mathrm{ind}(A_m(K))$ contains a cycle of length $m$ of nonzero non-isomorphisms (giving a $10$-dimensional counterexample with a short $2$-cycle at $m = 2$).
2. **Strictly triangular gentle counterexample** (`Mathoverflow335609.exists_triangular_counterexample`): For every field `K : Type u`, the connected $11$-dimensional gentle algebra $B(K)$ on $5$ vertices ($a : 0 \to 1$, $b : 1 \to 2$, $c : 2 \to 3$, $d : 3 \to 4$, $e : 0 \to 4$ modulo $ba = dc = 0$) is strictly triangular on $5$ vertices and has exact indecomposable count $14$; every indecomposable left module in `ModuleCat.{u} B` is finite-dimensional, exceptional, and of projective dimension at most $2$, yet $\mathrm{ind}(B(K))$ admits a short cycle $M_{1043} \to P(1) \to M_{1043}$ of length $2$ of nonzero non-isomorphisms.
3. **Disproof of both formulations of MathOverflow 335609** (`Mathoverflow335609.not_representation_directed_of_representation_finite`, `Mathoverflow335609.mathoverflow_335609`).

## Repository Layout

| Path | Description |
| :--- | :--- |
| `Mathoverflow335609.lean` | Complete self-contained Lean 4 proof (5,213 lines, 8 selective Mathlib imports) |
| `Challenge.lean` | Pure-Mathlib statement module (104 lines) for independent `comparator` verification |
| `Solution.lean` | Solution entry point importing `Mathoverflow335609` |
| `comparator.json` | Configuration verifying all 4 exported theorems with `propext`, `Classical.choice`, `Quot.sound` |
| `paper/mathoverflow_335609.tex` | Companion AMS LaTeX paper (14 pages) |
| `paper/mathoverflow_335609.pdf` | Compiled PDF of the companion paper |
| `formalization.yaml` | Schema-validated `formalization.yaml` (`v0.4`) metadata |

## Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```

Every exported theorem depends solely on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero custom axioms, zero computational reflection (`decide` / `native_decide`), and zero `maxHeartbeats` overrides.
