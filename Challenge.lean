module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Exponential

@[expose] public section

open Cardinal Ordinal
open scoped Cardinal

universe u

/--
`OrdinalRamsey α β γ` asserts the ordinal Ramsey property `α → (β, γ)²`.

It states that for any 2-coloring of the complete graph on the ordinal `α`,
one of the following must hold:
* There is a red clique which is order-isomorphic to `β` (a red `K_β`).
* There is a blue clique which is order-isomorphic to `γ` (a blue `K_γ`).
-/
def OrdinalRamsey (α β γ : Ordinal.{u}) : Prop :=
  ∀ red blue : SimpleGraph α.ToType, IsCompl red blue →
    (∃ s, red.IsClique s ∧ typeLT s = β) ∨
    (∃ s, blue.IsClique s ∧ typeLT s = γ)

namespace Erdos1169

namespace erdos_1169.variants

/--
**Hajnal (1971), assuming CH.** Under the Continuum Hypothesis,
$\omega_1^2 \not\to (\omega_1^2, k)^2$ holds for every finite $k \ge 3$.
-/
theorem hajnal_under_ch (hCH : 𝔠 = ℵ_ 1) :
    ∀ k : ℕ, 3 ≤ k → ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (k : Ordinal) := by
  sorry

end erdos_1169.variants

end Erdos1169
