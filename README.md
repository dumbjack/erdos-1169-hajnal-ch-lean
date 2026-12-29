# Erdős Problem 1169: Hajnal's Negative Ordinal Partition Relation under CH

A Lean 4 formalization of a known conditional variant of Erdős Problem #1169: Hajnal's (1971) theorem that under the Continuum Hypothesis ($\mathfrak{c} = \aleph_1$), the ordinal partition relation $\omega_1^2 \not\to (\omega_1^2, k)^2$ holds for every finite $k \ge 3$.

## 1. Problem Background and Mathematical Statement

Erdős Problem #1169 (originally posed by Erdős and Hajnal) asks whether the ordinal partition relation
$$\omega_1^2 \not\to (\omega_1^2, 3)^2$$
holds in ZFC. In 1971, András Hajnal proved that this negative partition relation holds under the Continuum Hypothesis (CH): there exists a triangle-free graph on a well-ordered set of order type $\omega_1^2$ containing no independent set of order type $\omega_1^2$. By monotonicity in the blue target, the same witness establishes $\omega_1^2 \not\to (\omega_1^2, k)^2$ for every natural number $k \ge 3$.

Note that this repository formalizes only the known conditional theorem under CH (`Erdos1169.erdos_1169.variants.hajnal_under_ch`). The unconditional ZFC status of $\omega_1^2 \not\to (\omega_1^2, 3)^2$ remains open and is not addressed here.

## 2. Formalized Statement

In `Challenge.lean` and `Solution.lean`, using the exact `OrdinalRamsey` predicate from `google-deepmind/formal-conjectures`:

```lean
theorem Erdos1169.erdos_1169.variants.hajnal_under_ch (hCH : 𝔠 = ℵ_ 1) :
    ∀ k : ℕ, 3 ≤ k → ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (k : Ordinal)
```

## 3. Upstream Alignment Verification

| Theorem | Upstream File | Upstream Commit | Alignment Status |
| :--- | :--- | :--- | :--- |
| `Erdos1169.erdos_1169.variants.hajnal_under_ch` | `FormalConjectures/ErdosProblems/1169.lean` | `c8b869aeaa24002d8dc79ffdaab3165a7212cf40` | **EXACT** |

The target statement and `OrdinalRamsey` definition are copied verbatim from `FormalConjectures/ErdosProblems/1169.lean` and `FormalConjecturesForMathlib/SetTheory/Ordinal/PartitionRelation.lean` at commit `c8b869aeaa24002d8dc79ffdaab3165a7212cf40`.

## 4. Proof Overview

1. **Monotonicity Reduction**: Reduce $\omega_1^2 \not\to (\omega_1^2, k)^2$ for $k \ge 3$ to $k = 3$ via `ordinalRamsey_mono_blue`.
2. **Coordinate Representation and Row Decomposition**: Identify $(\omega_1^2).\text{ToType}$ order-isomorphically with the lexicographic product $W \times_{\mathrm{lex}} W$ where $W = \omega_1.\text{ToType}$. Prove (`uncountable_rows_of_typeLT_eq_omega1_sq`) that any subset $X \subseteq W \times_{\mathrm{lex}} W$ of order type $\omega_1^2$ has uncountably many rows $\alpha \in W$ whose column slice $X_\alpha = \{\beta \in W : (\alpha, \beta) \in X\}$ is uncountable.
3. **CH Enumeration**: From `hCH : 𝔠 = ℵ_ 1` (lifted across universes), obtain a surjection `enum : W → (ℕ → W) × (ℕ → ℕ → W)` enumerating all countable interleaved row-column configurations.
4. **Transfinite Recursion on Second Coordinate**: By well-founded recursion on $\beta_0 \in W$, construct backward neighbor sets $N^-(\alpha_0, \beta_0) \subseteq \{(\alpha', \beta') : \alpha_0 < \alpha' < \beta_0,\; \beta' < \beta_0\}$ maintaining three invariants:
   - boundedness below $\beta_0$ with $\alpha_0 < \alpha'$,
   - at most one neighbor per row $\alpha'$, and
   - pairwise independence in the already-constructed graph on $W \times \beta_0$,
   while hitting every valid enumerated configuration `enum ξ` with $\xi < \beta_0$.
5. **Triangle-Freeness and Independent-Set Obstruction**: Any triangle in the resulting symmetric graph has a unique vertex of maximum second coordinate, whose two lower neighbors would violate independence (`hajnalGraph_cliqueFree_three`). Conversely, any set $X$ of order type $\omega_1^2$ yields an interleaved configuration `t = enum ξ` inside $X$ and a vertex $(\alpha_0, \beta_0) \in X$ above all coordinates of $t$ and $\xi$, forcing an edge inside $X$ (`hajnalGraph_no_indep_omega1_sq`).

## 5. Repository Structure

- `Challenge.lean` — Target theorem statement (`sorry` placeholder) and `OrdinalRamsey` definition matching upstream.
- `Solution.lean` — Complete self-contained Lean 4 proof (0 `sorry`, 0 warnings).
- `comparator.json` — Verification manifest for `Challenge` vs `Solution`.
- `formalization.yaml` — Palomar Registry metadata.
- `.github/workflows/palomar-preflight.yml` — Automated Palomar Preflight verification workflow.
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` — Lake build configuration (`leanprover/lean4:v4.36.0`).

## 6. Verification and Reproducibility

```bash
lake build Challenge Solution
```

Axiom verification:
```text
'Erdos1169.erdos_1169.variants.hajnal_under_ch' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 7. Dependencies and Toolchain

- Lean 4: `leanprover/lean4:v4.36.0`
- Mathlib revision: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

## 8. Limitations and Scope

- Proves only the conditional CH variant (`hajnal_under_ch`), not the open ZFC question `erdos_1169`.
- Verification is mechanical (Lean kernel, Lake build, axiom audit, comparator check); no independent human mathematical review is claimed.

## 9. References

- A. Hajnal, *A negative partition relation*, Proc. Nat. Acad. Sci. U.S.A. **68** (1971), no. 1, 142–144. DOI: [10.1073/pnas.68.1.142](https://doi.org/10.1073/pnas.68.1.142).
- Erdős Problems Database, [Problem #1169](https://www.erdosproblems.com/1169).
- Google DeepMind `formal-conjectures`, [`FormalConjectures/ErdosProblems/1169.lean`](https://github.com/google-deepmind/formal-conjectures/blob/c8b869aeaa24002d8dc79ffdaab3165a7212cf40/FormalConjectures/ErdosProblems/1169.lean).

## 10. Authorship and AI Assistance Disclosure

- **Author & Maintainer**: 洪浩淼 (Hong Haomiao)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

This project was initiated and directed by Hong Haomiao (dumbjack), who selected the mathematical targets, established the evaluation criteria, and coordinated the AI-assisted formalization workflow. AI systems generated the Lean proofs and assisted with debugging, verification, and documentation.

## 11. License

Original code in this repository is licensed under the Apache License 2.0 (`LICENSE`). Target problem statements are adapted from `google-deepmind/formal-conjectures` under Apache-2.0.
