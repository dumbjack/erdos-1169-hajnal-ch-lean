module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Exponential
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Hom.Lex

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

section HajnalProof

private abbrev W : Type u := (ω_ 1 : Ordinal.{u}).ToType

private lemma type_W : Ordinal.type ((· < ·) : W.{u} → W.{u} → Prop) = ω_ 1 :=
  Ordinal.type_toType (ω_ 1)

private lemma card_W : #W.{u} = ℵ_ 1 := by
  have h := congrArg Ordinal.card type_W.{u}
  rw [Ordinal.card_type, ← Cardinal.ord_aleph 1, Cardinal.card_ord] at h
  exact h

private lemma typein_lt_omega1 (a : W.{u}) :
    Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) a < ω_ 1 :=
  lt_of_lt_of_eq (Ordinal.typein_lt_type (· < ·) a) type_W

private lemma countable_Iio_W (a : W.{u}) : ({ x : W.{u} | x < a }).Countable := by
  have hlt : Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) a < (ℵ_ 1 : Cardinal.{u}).ord := by
    rw [Cardinal.ord_aleph 1]
    exact typein_lt_omega1 a
  have htype : Ordinal.type ((· < ·) : { x : W.{u} | x < a } → { x : W.{u} | x < a } → Prop) =
      Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) a := rfl
  have hcard : #({ x : W.{u} | x < a }) < ℵ_ 1 := by
    have hc : #({ x : W.{u} | x < a }) = (Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) a).card := by
      rw [← htype, Ordinal.card_type]
    rw [hc]
    exact Cardinal.lt_ord.mp hlt
  have hle : #({ x : W.{u} | x < a }) ≤ ℵ₀ := by
    rw [← Cardinal.succ_aleph0] at hcard
    exact Order.le_of_lt_succ hcard
  exact Cardinal.mk_le_aleph0_iff.mp hle

private lemma countable_Iic_W (a : W.{u}) : ({ x : W.{u} | x ≤ a }).Countable := by
  have hsub : { x : W.{u} | x ≤ a } = insert a { x : W.{u} | x < a } := by
    ext x
    simp [le_iff_eq_or_lt]
  rw [hsub]
  exact (countable_Iio_W a).insert a

private lemma not_countable_W : ¬ (Set.univ : Set W.{u}).Countable := by
  intro hc
  have hle : #W.{u} ≤ ℵ₀ := by
    rw [← Cardinal.mk_univ]
    exact Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype
  rw [card_W] at hle
  have hlt : (ℵ₀ : Cardinal.{u}) < ℵ_ 1 := by
    rw [← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle hlt

private lemma exists_gt_of_countable {A : Set W.{u}} (hA : A.Countable) :
    ∃ b : W.{u}, ∀ a ∈ A, a < b := by
  by_contra h
  push Not at h
  have huniv : (Set.univ : Set W.{u}) ⊆ ⋃ a ∈ A, { x : W.{u} | x ≤ a } := by
    intro x _
    obtain ⟨a, ha, hxa⟩ := h x
    exact Set.mem_biUnion ha hxa
  have hc : (Set.univ : Set W.{u}).Countable :=
    (hA.biUnion fun a _ => countable_Iic_W a).mono huniv
  exact not_countable_W hc

private lemma exists_mem_gt_of_not_countable {A : Set W.{u}} (hA : ¬ A.Countable) (b : W.{u}) :
    ∃ a ∈ A, b < a := by
  by_contra h
  push Not at h
  have hsub : A ⊆ { x : W.{u} | x ≤ b } := fun x hx => h x hx
  exact hA ((countable_Iic_W b).mono hsub)

private lemma exists_injective_nat_of_not_countable {A : Set W.{u}} (hA : ¬ A.Countable) :
    ∃ f : ℕ → W.{u}, Function.Injective f ∧ ∀ n, f n ∈ A := by
  have hinf : A.Infinite := fun hfin => hA hfin.countable
  let emb := hinf.natEmbedding
  exact ⟨fun n => (emb n).1, fun a b h => emb.injective (Subtype.ext h), fun n => (emb n).2⟩

/-! ### Cardinality under CH and enumeration of targets -/

private abbrev Target : Type u := (ℕ → W.{u}) × (ℕ → ℕ → W.{u})

private lemma two_power_aleph0_eq_aleph1.{v, w} (hCH : (𝔠 : Cardinal.{v}) = ℵ_ 1) :
    (2 : Cardinal.{w}) ^ (ℵ₀ : Cardinal.{w}) = ℵ_ 1 := by
  have hv : (2 : Cardinal.{v}) ^ (ℵ₀ : Cardinal.{v}) = ℵ_ 1 := by
    simpa [Cardinal.two_power_aleph0] using hCH
  have h0 : (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) = ℵ_ 1 := by
    apply (Cardinal.lift_inj.{0, v}).mp
    simpa [Cardinal.lift_power, Cardinal.lift_two, Cardinal.lift_aleph0, Cardinal.lift_aleph] using hv
  have hw := congrArg Cardinal.lift.{w, 0} h0
  simpa [Cardinal.lift_power, Cardinal.lift_two, Cardinal.lift_aleph0, Cardinal.lift_aleph] using hw

private lemma exists_surjective_enum.{v, w} (hCH : (𝔠 : Cardinal.{v}) = ℵ_ 1) :
    ∃ enum : W.{w} → Target.{w}, Function.Surjective enum := by
  have hCHw : (2 : Cardinal.{w}) ^ (ℵ₀ : Cardinal.{w}) = ℵ_ 1 :=
    two_power_aleph0_eq_aleph1.{v, w} hCH
  have hfun1 : #(ℕ → W.{w}) = ℵ_ 1 := by
    rw [Cardinal.mk_arrow, card_W, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    rw [← hCHw, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hfun2 : #(ℕ → ℕ → W.{w}) = ℵ_ 1 := by
    rw [Cardinal.mk_arrow, hfun1, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_id']
    rw [← hCHw, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
  have hcard : #Target.{w} = #W.{w} := by
    dsimp [Target]
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hfun1, hfun2, card_W]
    exact Cardinal.mul_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
  exact ⟨e, e.surjective⟩

/-! ### Order type of `W ×ₗ W` and uncountably many uncountable rows -/

private lemma type_W_lex_W :
    Ordinal.type ((· < ·) : W.{u} ×ₗ W.{u} → W.{u} ×ₗ W.{u} → Prop) = (ω_ 1) ^ (2 : ℕ) := by
  have h1 : Ordinal.type ((· < ·) : W.{u} ×ₗ W.{u} → W.{u} ×ₗ W.{u} → Prop) =
      Ordinal.type ((· < ·) : W.{u} → W.{u} → Prop) *
      Ordinal.type ((· < ·) : W.{u} → W.{u} → Prop) :=
    Ordinal.type_prod_lex ((· < ·) : W.{u} → W.{u} → Prop) ((· < ·) : W.{u} → W.{u} → Prop)
  rw [h1, type_W, sq]

private lemma typeLT_le_omega1_of_countable_init {X : Set (W.{u} ×ₗ W.{u})}
    (hinit : ∀ p ∈ X, ({ q : W.{u} ×ₗ W.{u} | q ∈ X ∧ q < p }).Countable) :
    typeLT X ≤ ω_ 1 := by
  by_contra hlt
  push Not at hlt
  have hlt' : ω_ 1 < Ordinal.type ((· < ·) : X → X → Prop) := hlt
  obtain ⟨p, hp⟩ := Ordinal.typein_surj ((· < ·) : X → X → Prop) hlt'
  have hcard_lt : #({ q : X | q < p }) = ℵ_ 1 := by
    have h1 : Ordinal.type ((· < ·) : { q : X | q < p } → { q : X | q < p } → Prop) =
        Ordinal.typein ((· < ·) : X → X → Prop) p := rfl
    have h2 : Ordinal.type ((· < ·) : { q : X | q < p } → { q : X | q < p } → Prop) = ω_ 1 :=
      h1.trans hp
    have h3 := congrArg Ordinal.card h2
    rw [Ordinal.card_type] at h3
    exact h3.trans (by rw [← Cardinal.ord_aleph 1, Cardinal.card_ord])
  have hc : ({ q : X | q < p }).Countable := by
    have hsub : Set.Countable { q : W.{u} ×ₗ W.{u} | q ∈ X ∧ q < p.1 } := hinit p.1 p.2
    refine (hsub.preimage Subtype.val_injective).mono ?_
    intro q hq
    exact ⟨q.2, hq⟩
  have hle : #({ q : X | q < p }) ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype
  rw [hcard_lt] at hle
  have : (ℵ₀ : Cardinal.{u}) < ℵ_ 1 := by
    rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  exact not_lt_of_ge hle this

private lemma uncountable_rows_of_typeLT_eq_omega1_sq {X : Set (W.{u} ×ₗ W.{u})}
    (hX : typeLT X = (ω_ 1) ^ (2 : ℕ)) :
    ¬ ({ α : W.{u} | ¬ ({ β : W.{u} | toLex (α, β) ∈ X }).Countable }).Countable := by
  set S : Set W.{u} := { α : W.{u} | ¬ ({ β : W.{u} | toLex (α, β) ∈ X }).Countable }
  intro hSc
  obtain ⟨α_sup, hα_sup⟩ := exists_gt_of_countable hSc
  let X₁ : Set (W.{u} ×ₗ W.{u}) := { p | p ∈ X ∧ (ofLex p).1 < α_sup }
  let X₂ : Set (W.{u} ×ₗ W.{u}) := { p | p ∈ X ∧ α_sup ≤ (ofLex p).1 }
  let eSplit : X ≃o (X₁ ⊕ₗ X₂) :=
    { toFun := fun p =>
        if h : (ofLex p.1).1 < α_sup then toLex (Sum.inl ⟨p.1, p.2, h⟩)
        else toLex (Sum.inr ⟨p.1, p.2, not_lt.mp h⟩)
      invFun := fun s =>
        match ofLex s with
        | Sum.inl p => ⟨p.1, p.2.1⟩
        | Sum.inr p => ⟨p.1, p.2.1⟩
      left_inv := fun p => by
        dsimp only
        by_cases h : (ofLex p.1).1 < α_sup
        · rw [dite_eq_left h, ofLex_toLex]
        · rw [dite_eq_right h, ofLex_toLex]
      right_inv := fun s => by
        cases hs : ofLex s with
        | inl p =>
          have h : s = toLex (Sum.inl p) := by rw [← hs, toLex_ofLex]
          subst h; dsimp only; rw [hs]; dsimp only; rw [dite_eq_left p.2.2]
        | inr p =>
          have h : s = toLex (Sum.inr p) := by rw [← hs, toLex_ofLex]
          subst h
          have hnot : ¬ (ofLex p.1).1 < α_sup := not_lt.mpr p.2.2
          dsimp only; rw [hs]; dsimp only; rw [dite_eq_right hnot]
      map_rel_iff' := by
        intro a b
        by_cases ha : (ofLex a.1).1 < α_sup <;> by_cases hb : (ofLex b.1).1 < α_sup
        · change (if h : _ then _ else _) ≤ (if h : _ then _ else _) ↔ _
          rw [dite_eq_left ha, dite_eq_left hb]
          exact ⟨fun h => by cases h; assumption, fun h => Sum.Lex.inl h⟩
        · have hb' : α_sup ≤ (ofLex b.1).1 := not_lt.mp hb
          change (if h : _ then _ else _) ≤ (if h : _ then _ else _) ↔ _
          rw [dite_eq_left ha, dite_eq_right hb]
          constructor
          · intro _
            exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl (lt_of_lt_of_le ha hb')))
          · intro _
            exact Sum.Lex.sep _ _
        · have ha' : α_sup ≤ (ofLex a.1).1 := not_lt.mp ha
          change (if h : _ then _ else _) ≤ (if h : _ then _ else _) ↔ _
          rw [dite_eq_right ha, dite_eq_left hb]
          constructor
          · intro h
            cases h
          · intro hle
            exfalso
            have h1 : (ofLex a.1).1 ≤ (ofLex b.1).1 := by
              rcases eq_or_lt_of_le hle with heq | hlt
              · rw [congrArg (fun x : X => (ofLex x.1).1) heq]
              · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, _⟩
                · exact le_of_lt h1
                · exact le_of_eq h1
            exact not_lt_of_ge (le_trans ha' h1) hb
        · change (if h : _ then _ else _) ≤ (if h : _ then _ else _) ↔ _
          rw [dite_eq_right ha, dite_eq_right hb]
          exact ⟨fun h => by cases h; assumption, fun h => Sum.Lex.inr h⟩ }
  have hsum : typeLT X = typeLT X₁ + typeLT X₂ := by
    have h1 : typeLT X = Ordinal.type ((· < ·) : (X₁ ⊕ₗ X₂) → (X₁ ⊕ₗ X₂) → Prop) :=
      Ordinal.type_eq.mpr ⟨eSplit.toRelIsoLT⟩
    rw [h1]
    exact Ordinal.type_sum_lex ((· < ·) : X₁ → X₁ → Prop) ((· < ·) : X₂ → X₂ → Prop)
  -- Bound typeLT X₁ ≤ ω_1 * typein (<) α_sup
  have hX1_le : typeLT X₁ ≤ ω_ 1 * Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup := by
    let I := { α : W.{u} | α < α_sup }
    let emb : X₁ ↪o (I ×ₗ W.{u}) :=
      { toFun := fun p => toLex (⟨(ofLex p.1).1, p.2.2⟩, (ofLex p.1).2)
        inj' := fun a b h => by
          have h1 := congrArg (fun x => (ofLex x).1.1) h
          have h2 := congrArg (fun x => (ofLex x).2) h
          exact Subtype.ext (by
            apply Equiv.injective ofLex
            exact Prod.ext h1 h2)
        map_rel_iff' := by
          intro a b
          simp only [Prod.Lex.le_iff]
          constructor
          · intro h
            rcases h with h1 | ⟨h1, h2⟩
            · exact le_of_lt (Prod.Lex.lt_iff.mpr (Or.inl h1))
            · exact Prod.Lex.le_iff.mpr (Or.inr ⟨congrArg Subtype.val h1, h2⟩)
          · intro h
            rcases eq_or_lt_of_le h with rfl | hlt
            · exact Or.inr ⟨rfl, le_rfl⟩
            · rcases Prod.Lex.lt_iff.mp hlt with h1 | ⟨h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨Subtype.ext h1, le_of_lt h2⟩ }
    have hle1 : typeLT X₁ ≤ Ordinal.type ((· < ·) : (I ×ₗ W.{u}) → (I ×ₗ W.{u}) → Prop) :=
      Ordinal.type_le_iff'.mpr ⟨OrderEmbedding.ltEmbedding emb⟩
    have htypeI : Ordinal.type ((· < ·) : I → I → Prop) =
        Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup := rfl
    have hlex : Ordinal.type ((· < ·) : (I ×ₗ W.{u}) → (I ×ₗ W.{u}) → Prop) =
        ω_ 1 * Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup := by
      have h0 : Ordinal.type ((· < ·) : (I ×ₗ W.{u}) → (I ×ₗ W.{u}) → Prop) =
          Ordinal.type ((· < ·) : W.{u} → W.{u} → Prop) *
          Ordinal.type ((· < ·) : I → I → Prop) :=
        Ordinal.type_prod_lex ((· < ·) : W.{u} → W.{u} → Prop) ((· < ·) : I → I → Prop)
      rw [h0, type_W, htypeI]
    exact hlex ▸ hle1
  -- Bound typeLT X₂ ≤ ω_1
  have hX2_le : typeLT X₂ ≤ ω_ 1 := by
    apply typeLT_le_omega1_of_countable_init
    intro p hp
    have hsub : { q : W.{u} ×ₗ W.{u} | q ∈ X₂ ∧ q < p } ⊆
        ⋃ γ ∈ { x : W.{u} | α_sup ≤ x ∧ x ≤ (ofLex p).1 },
          (fun β => toLex (γ, β)) '' { β : W.{u} | toLex (γ, β) ∈ X } := by
      intro q ⟨hq2, hqp⟩
      have hq1_le : (ofLex q).1 ≤ (ofLex p).1 := by
        rcases Prod.Lex.lt_iff.mp hqp with h1 | ⟨h1, _⟩
        · exact le_of_lt h1
        · exact le_of_eq h1
      refine Set.mem_biUnion ⟨hq2.2, hq1_le⟩ ?_
      refine ⟨(ofLex q).2, ?_, by simp⟩
      simpa using hq2.1
    have hrows_c : ({ x : W.{u} | α_sup ≤ x ∧ x ≤ (ofLex p).1 }).Countable :=
      (countable_Iic_W (ofLex p).1).mono fun x hx => hx.2
    refine (hrows_c.biUnion fun γ hγ => ?_).mono hsub
    have hnotS : γ ∉ S := fun hγS => not_lt_of_ge hγ.1 (hα_sup γ hγS)
    have hcol_c : ({ β : W.{u} | toLex (γ, β) ∈ X }).Countable := by
      dsimp [S] at hnotS
      exact of_not_not hnotS
    exact hcol_c.image _
  -- Combine: typeLT X ≤ ω_1 * typein α_sup + ω_1 = ω_1 * (typein α_sup + 1) < ω_1^2
  have hlt_w1 : Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup < ω_ 1 :=
    typein_lt_omega1 α_sup
  have hsucc_lt : Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup + 1 < ω_ 1 := by
    have hcard_lt : (Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup).card < ℵ_ 1 := by
      apply Cardinal.lt_ord.mp
      rw [Cardinal.ord_aleph 1]
      exact hlt_w1
    have hcard_add : (Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup + 1).card < ℵ_ 1 := by
      rw [Ordinal.card_add, Ordinal.card_one]
      have h1 : (1 : Cardinal.{u}) < ℵ_ 1 := by
        calc (1 : Cardinal.{u}) = ((1 : ℕ) : Cardinal.{u}) := by simp
          _ < ℵ₀ := Cardinal.natCast_lt_aleph0
          _ < ℵ_ 1 := by rw [← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
      exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hcard_lt h1
    exact lt_of_lt_of_eq (Cardinal.lt_ord.mpr hcard_add) (Cardinal.ord_aleph 1)
  have hw1_pos : (0 : Ordinal.{u}) < ω_ 1 := by
    rw [← Cardinal.ord_aleph 1]
    exact Cardinal.ord_pos.mpr (Cardinal.aleph_pos 1)
  have hfinal : typeLT X < (ω_ 1) ^ (2 : ℕ) := by
    calc typeLT X
        = typeLT X₁ + typeLT X₂ := hsum
      _ ≤ ω_ 1 * Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup + ω_ 1 :=
          add_le_add hX1_le hX2_le
      _ = ω_ 1 * (Ordinal.typein ((· < ·) : W.{u} → W.{u} → Prop) α_sup + 1) := by
          rw [mul_add, mul_one]
      _ < ω_ 1 * ω_ 1 := mul_lt_mul_of_pos_left hsucc_lt hw1_pos
      _ = (ω_ 1) ^ (2 : ℕ) := (sq _).symm
  exact (ne_of_lt hfinal) hX

/-! ### Hajnal's triangle-free graph construction on `W × W` -/

private def Valid (t : Target.{u}) (α₀ β₀ : W.{u}) : Prop :=
  (∀ m, α₀ < t.1 m) ∧
  (∀ m, t.1 m < β₀) ∧
  (∀ m k, t.1 m < t.2 m k) ∧
  (∀ m k, t.2 m k < β₀) ∧
  (∀ m, Function.Injective (t.2 m)) ∧
  (∀ m k, t.2 m k < t.1 (m + 1))

private lemma valid_strictMono_fst {t : Target.{u}} {α₀ β₀ : W.{u}} (ht : Valid t α₀ β₀) :
    StrictMono t.1 :=
  strictMono_nat_of_lt_succ fun m => lt_trans (ht.2.2.1 m 0) (ht.2.2.2.2.2 m 0)

private lemma valid_snd_lt_fst_of_lt {t : Target.{u}} {α₀ β₀ : W.{u}} (ht : Valid t α₀ β₀)
    {m₁ m₂ : ℕ} (h : m₁ < m₂) (k : ℕ) : t.2 m₁ k < t.1 m₂ := by
  have hle : m₁ + 1 ≤ m₂ := h
  exact lt_of_lt_of_le (ht.2.2.2.2.2 m₁ k) ((valid_strictMono_fst ht).monotone hle)

private noncomputable def buildStage (enum : W.{u} → Target.{u}) (β₀ : W.{u})
    (ih : ∀ β' < β₀, { f : W.{u} → Set (W.{u} × W.{u}) //
      (∀ α₀ u, u ∈ f α₀ → α₀ < u.1 ∧ u.1 < β' ∧ u.2 < β') ∧
      (∀ α₀ u v, u ∈ f α₀ → v ∈ f α₀ → u.1 = v.1 → u.2 = v.2) }) :
    { f : W.{u} → Set (W.{u} × W.{u}) //
      (∀ α₀ u, u ∈ f α₀ → α₀ < u.1 ∧ u.1 < β₀ ∧ u.2 < β₀) ∧
      (∀ α₀ u v, u ∈ f α₀ → v ∈ f α₀ → u.1 = v.1 → u.2 = v.2) ∧
      (∀ α₀ u v, u ∈ f α₀ → v ∈ f α₀ →
        ¬ (∃ (_ : v.2 < u.2) (hu : u.2 < β₀), v ∈ (ih u.2 hu).1 u.1)) ∧
      (∀ α₀ ξ, ξ < β₀ → Valid (enum ξ) α₀ β₀ →
        ∃ m k, ((enum ξ).1 m, (enum ξ).2 m k) ∈ f α₀) } := by
  classical
  let AdjP (u v : W.{u} × W.{u}) : Prop :=
    (∃ (_ : v.2 < u.2) (hu : u.2 < β₀), v ∈ (ih u.2 hu).1 u.1) ∨
    (∃ (_ : u.2 < v.2) (hv : v.2 < β₀), u ∈ (ih v.2 hv).1 v.1)
  have exists_next : ∀ (α₀ : W.{u}) (n : ℕ) (xs : Fin n → W.{u} × W.{u})
      (t : Target.{u}), Valid t α₀ β₀ →
      ∃ m k : ℕ,
        (∀ i : Fin n, t.1 m ≠ (xs i).1) ∧
        (∀ i : Fin n, ¬ AdjP (t.1 m, t.2 m k) (xs i)) := by
    intro α₀ n xs t ht
    have hfin_m : Set.Finite { m : ℕ | ∃ i : Fin n,
        t.1 m = (xs i).1 ∨ (t.1 m ≤ (xs i).1 ∧ ∃ k, (xs i).1 < t.2 m k) } := by
      have hunion : { m : ℕ | ∃ i : Fin n,
          t.1 m = (xs i).1 ∨ (t.1 m ≤ (xs i).1 ∧ ∃ k, (xs i).1 < t.2 m k) } =
          ⋃ i : Fin n, ({ m : ℕ | t.1 m = (xs i).1 } ∪
            { m : ℕ | t.1 m ≤ (xs i).1 ∧ ∃ k, (xs i).1 < t.2 m k }) := by
        ext m; simp
      rw [hunion]
      refine Set.finite_iUnion fun i => Set.Finite.union ?_ ?_
      · refine Set.Subsingleton.finite ?_
        intro m₁ hm₁ m₂ hm₂
        exact (valid_strictMono_fst ht).injective (hm₁.trans hm₂.symm)
      · refine Set.Subsingleton.finite ?_
        intro m₁ ⟨h1a, k₁, h1b⟩ m₂ ⟨h2a, k₂, h2b⟩
        rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
        · exfalso
          have := valid_snd_lt_fst_of_lt ht hlt k₁
          exact not_lt_of_ge h2a (lt_trans h1b this)
        · exact heq
        · exfalso
          have := valid_snd_lt_fst_of_lt ht hgt k₂
          exact not_lt_of_ge h1a (lt_trans h2b this)
    obtain ⟨m, hm_not⟩ := (Set.infinite_univ.sdiff hfin_m).nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_exists, not_or] at hm_not
    have hfin_k : Set.Finite { k : ℕ | ∃ i : Fin n, AdjP (t.1 m, t.2 m k) (xs i) } := by
      have hunion : { k : ℕ | ∃ i : Fin n, AdjP (t.1 m, t.2 m k) (xs i) } =
          ⋃ i : Fin n, { k : ℕ | AdjP (t.1 m, t.2 m k) (xs i) } := by
        ext k; simp
      rw [hunion]
      refine Set.finite_iUnion fun i => Set.Subsingleton.finite ?_
      intro k₁ hk₁ k₂ hk₂
      have hno_left : ∀ k, ¬ (∃ (_ : (xs i).2 < t.2 m k) (hu : t.2 m k < β₀),
          xs i ∈ (ih (t.2 m k) hu).1 (t.1 m)) := by
        intro k ⟨_, hu, hmem⟩
        have hb := (ih (t.2 m k) hu).2.1 (t.1 m) (xs i) hmem
        exact (hm_not i).2 ⟨le_of_lt hb.1, k, hb.2.1⟩
      rcases hk₁ with hL1 | ⟨_, hv1, hmem1⟩
      · exact (hno_left k₁ hL1).elim
      rcases hk₂ with hL2 | ⟨_, hv2, hmem2⟩
      · exact (hno_left k₂ hL2).elim
      have heq_snd : t.2 m k₁ = t.2 m k₂ :=
        (ih (xs i).2 hv1).2.2 (xs i).1 (t.1 m, t.2 m k₁) (t.1 m, t.2 m k₂) hmem1 hmem2 rfl
      exact ht.2.2.2.2.1 m heq_snd
    obtain ⟨k, hk_not⟩ := (Set.infinite_univ.sdiff hfin_k).nonempty
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_ofPred_eq, not_exists] at hk_not
    exact ⟨m, k, fun i => (hm_not i).1, hk_not⟩
  let mkNbr (α₀ : W.{u}) :
      { S : Set (W.{u} × W.{u}) //
        (∀ u ∈ S, α₀ < u.1 ∧ u.1 < β₀ ∧ u.2 < β₀) ∧
        (∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u.2 = v.2) ∧
        (∀ u ∈ S, ∀ v ∈ S, ¬ (∃ (_ : v.2 < u.2) (hu : u.2 < β₀), v ∈ (ih u.2 hu).1 u.1)) ∧
        (∀ ξ, ξ < β₀ → Valid (enum ξ) α₀ β₀ → ∃ m k, ((enum ξ).1 m, (enum ξ).2 m k) ∈ S) } := by
    let I : Set W.{u} := { ξ : W.{u} | ξ < β₀ ∧ Valid (enum ξ) α₀ β₀ }
    by_cases hIne : I.Nonempty
    · have hIc : I.Countable := (countable_Iio_W β₀).mono fun ξ hξ => hξ.1
      have hsurj := hIc.exists_surjective hIne
      let g : ℕ → I := Classical.choose hsurj
      have hg : Function.Surjective g := Classical.choose_spec hsurj
      let step : ∀ n : ℕ, { xs : Fin n → W.{u} × W.{u} //
          (∀ i, α₀ < (xs i).1 ∧ (xs i).1 < β₀ ∧ (xs i).2 < β₀) ∧
          (∀ i j, i ≠ j → (xs i).1 ≠ (xs j).1) ∧
          (∀ i j, ¬ AdjP (xs i) (xs j)) ∧
          (∀ i : Fin n, ∃ m k, xs i = ((enum (g i.1).1).1 m, (enum (g i.1).1).2 m k)) } := by
        intro n
        induction n with
        | zero =>
          exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        | succ n prev =>
          have hval : Valid (enum (g n).1) α₀ β₀ := (g n).2.2
          have hex := exists_next α₀ n prev.1 (enum (g n).1) hval
          let m := Classical.choose hex
          let k := Classical.choose (Classical.choose_spec hex)
          have hspec := Classical.choose_spec (Classical.choose_spec hex)
          let xnew : W.{u} × W.{u} := ((enum (g n).1).1 m, (enum (g n).1).2 m k)
          refine ⟨Fin.snoc prev.1 xnew, ?_, ?_, ?_, ?_⟩
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last]
              exact ⟨hval.1 m, hval.2.1 m, hval.2.2.2.1 m k⟩
            · intro j; rw [Fin.snoc_castSucc]; exact prev.2.1 j
          · intro i j
            refine Fin.lastCases ?_ ?_ i
            · refine Fin.lastCases ?_ ?_ j
              · intro hij; exact (hij rfl).elim
              · intro j' _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hspec.1 j'
            · intro i'
              refine Fin.lastCases ?_ ?_ j
              · intro _; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (hspec.1 i').symm
              · intro j' hij; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact prev.2.2.1 i' j' (fun h => hij (congrArg Fin.castSucc h))
          · intro i j
            refine Fin.lastCases ?_ ?_ i
            · refine Fin.lastCases ?_ ?_ j
              · rw [Fin.snoc_last]
                rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact lt_irrefl _ h
              · intro j'; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hspec.2 j'
            · intro i'
              refine Fin.lastCases ?_ ?_ j
              · rw [Fin.snoc_castSucc, Fin.snoc_last]
                intro hadj
                exact hspec.2 i' hadj.symm
              · intro j'; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
                exact prev.2.2.2.1 i' j'
          · intro i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last]
              exact ⟨m, k, rfl⟩
            · intro j; rw [Fin.snoc_castSucc]; exact prev.2.2.2.2 j
      let x (n : ℕ) : W.{u} × W.{u} := (step (n + 1)).1 (Fin.last n)
      have hcoh : ∀ n (i : Fin n), (step n).1 i = x i.1 := by
        intro n
        induction n with
        | zero => intro i; exact i.elim0
        | succ n ih_n =>
          intro i
          refine Fin.lastCases ?_ ?_ i
          · rfl
          · intro j
            have hsnoc : (step (n + 1)).1 (Fin.castSucc j) = (step n).1 j := by
              change Fin.snoc (α := fun _ => W.{u} × W.{u}) (step n).1 _ (Fin.castSucc j) = (step n).1 j
              exact Fin.snoc_castSucc _ _ _
            rw [hsnoc]
            exact ih_n j
      refine ⟨Set.range x, ?_, ?_, ?_, ?_⟩
      · rintro _ ⟨n, rfl⟩
        exact (step (n + 1)).2.1 (Fin.last n)
      · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ hfst
        rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
        · exfalso
          have h1 := (step (n₂ + 1)).2.2.1 ⟨n₁, Nat.lt_succ_of_lt hlt⟩ (Fin.last n₂)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          rw [hcoh (n₂ + 1) ⟨n₁, Nat.lt_succ_of_lt hlt⟩, hcoh (n₂ + 1) (Fin.last n₂)] at h1
          exact h1 hfst
        · rfl
        · exfalso
          have h1 := (step (n₁ + 1)).2.2.1 ⟨n₂, Nat.lt_succ_of_lt hgt⟩ (Fin.last n₁)
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
          rw [hcoh (n₁ + 1) ⟨n₂, Nat.lt_succ_of_lt hgt⟩, hcoh (n₁ + 1) (Fin.last n₁)] at h1
          exact h1 hfst.symm
      · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩ hadj
        let N := max n₁ n₂ + 1
        have h1 : n₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
        have h2 : n₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
        have hno := (step N).2.2.2.1 ⟨n₁, h1⟩ ⟨n₂, h2⟩
        rw [hcoh N ⟨n₁, h1⟩, hcoh N ⟨n₂, h2⟩] at hno
        exact hno (Or.inl hadj)
      · intro ξ hξ hval
        obtain ⟨n, hn⟩ := hg ⟨ξ, hξ, hval⟩
        obtain ⟨m, k, hmk⟩ := (step (n + 1)).2.2.2.2 (Fin.last n)
        have hgn : (g (Fin.last n).1).1 = ξ := congrArg Subtype.val hn
        rw [hgn] at hmk
        exact ⟨m, k, n, hmk⟩
    · refine ⟨∅, by simp, by simp, by simp, ?_⟩
      intro ξ hξ hval
      exact (hIne ⟨ξ, hξ, hval⟩).elim
  exact ⟨fun α₀ => (mkNbr α₀).1,
    fun α₀ u hu => (mkNbr α₀).2.1 u hu,
    fun α₀ u v hu hv => (mkNbr α₀).2.2.1 u hu v hv,
    fun α₀ u v hu hv => (mkNbr α₀).2.2.2.1 u hu v hv,
    fun α₀ ξ hξ hval => (mkNbr α₀).2.2.2.2 ξ hξ hval⟩

private noncomputable def stageRec (enum : W.{u} → Target.{u}) :
    ∀ β₀ : W.{u}, { f : W.{u} → Set (W.{u} × W.{u}) //
      (∀ α₀ u, u ∈ f α₀ → α₀ < u.1 ∧ u.1 < β₀ ∧ u.2 < β₀) ∧
      (∀ α₀ u v, u ∈ f α₀ → v ∈ f α₀ → u.1 = v.1 → u.2 = v.2) } :=
  wellFounded_lt.fix fun β₀ ih =>
    let res := buildStage enum β₀ ih
    ⟨res.1, res.2.1, res.2.2.1⟩

private noncomputable def Nminus (enum : W.{u} → Target.{u}) (α₀ β₀ : W.{u}) :
    Set (W.{u} × W.{u}) :=
  (stageRec enum β₀).1 α₀

private lemma Nminus_eq_buildStage (enum : W.{u} → Target.{u}) (β₀ : W.{u}) :
    (stageRec enum β₀).1 = (buildStage enum β₀ (fun β' _ => stageRec enum β')).1 := by
  have h := wellFounded_lt.fix_eq (fun β₀ ih =>
    let res := buildStage enum β₀ ih
    ⟨res.1, res.2.1, res.2.2.1⟩) β₀
  exact congrArg Subtype.val h

private lemma Nminus_indep (enum : W.{u} → Target.{u}) (α₀ β₀ : W.{u})
    {u v : W.{u} × W.{u}} (hu : u ∈ Nminus enum α₀ β₀) (hv : v ∈ Nminus enum α₀ β₀)
    (hvu : v.2 < u.2) : v ∉ Nminus enum u.1 u.2 := by
  have hu' : u ∈ (buildStage enum β₀ (fun β' _ => stageRec enum β')).1 α₀ := by
    rwa [← Nminus_eq_buildStage]
  have hv' : v ∈ (buildStage enum β₀ (fun β' _ => stageRec enum β')).1 α₀ := by
    rwa [← Nminus_eq_buildStage]
  have hu_lt : u.2 < β₀ := ((stageRec enum β₀).2.1 α₀ u hu).2.2
  intro hmem
  exact (buildStage enum β₀ (fun β' _ => stageRec enum β')).2.2.2.1 α₀ u v hu' hv'
    ⟨hvu, hu_lt, hmem⟩

private lemma Nminus_hits (enum : W.{u} → Target.{u}) (α₀ β₀ ξ : W.{u})
    (hξ : ξ < β₀) (hval : Valid (enum ξ) α₀ β₀) :
    ∃ m k, ((enum ξ).1 m, (enum ξ).2 m k) ∈ Nminus enum α₀ β₀ := by
  rw [Nminus, Nminus_eq_buildStage]
  exact (buildStage enum β₀ (fun β' _ => stageRec enum β')).2.2.2.2 α₀ ξ hξ hval

private def hajnalGraph (enum : W.{u} → Target.{u}) : SimpleGraph (W.{u} ×ₗ W.{u}) where
  Adj u v :=
    ((ofLex v).2 < (ofLex u).2 ∧ ofLex v ∈ Nminus enum (ofLex u).1 (ofLex u).2) ∨
    ((ofLex u).2 < (ofLex v).2 ∧ ofLex u ∈ Nminus enum (ofLex v).1 (ofLex v).2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

private lemma hajnalGraph_cliqueFree_three (enum : W.{u} → Target.{u}) :
    (hajnalGraph enum).CliqueFree 3 := by
  intro s hs
  obtain ⟨u, v, w, huv, huw, hvw, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hne_uv : (ofLex u).2 ≠ (ofLex v).2 := by
    rcases huv with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ne_of_gt h; exact ne_of_lt h]
  have hne_uw : (ofLex u).2 ≠ (ofLex w).2 := by
    rcases huw with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ne_of_gt h; exact ne_of_lt h]
  have hne_vw : (ofLex v).2 ≠ (ofLex w).2 := by
    rcases hvw with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact ne_of_gt h; exact ne_of_lt h]
  have key : ∀ a b c : W.{u} ×ₗ W.{u},
      (hajnalGraph enum).Adj a b → (hajnalGraph enum).Adj a c → (hajnalGraph enum).Adj b c →
      (ofLex a).2 < (ofLex c).2 → (ofLex b).2 < (ofLex c).2 → False := by
    intro a b c hab hac hbc ha hc
    have haN : ofLex a ∈ Nminus enum (ofLex c).1 (ofLex c).2 := by
      rcases hac with ⟨hlt, _⟩ | ⟨_, hmem⟩
      · exact (lt_asymm ha hlt).elim
      · exact hmem
    have hbN : ofLex b ∈ Nminus enum (ofLex c).1 (ofLex c).2 := by
      rcases hbc with ⟨hlt, _⟩ | ⟨_, hmem⟩
      · exact (lt_asymm hc hlt).elim
      · exact hmem
    rcases hab with ⟨hba, hmem⟩ | ⟨hab', hmem⟩
    · exact Nminus_indep enum (ofLex c).1 (ofLex c).2 haN hbN hba hmem
    · exact Nminus_indep enum (ofLex c).1 (ofLex c).2 hbN haN hab' hmem
  rcases lt_or_gt_of_ne hne_uv with huv2 | hvu2
  · rcases lt_or_gt_of_ne hne_vw with hvw2 | hwv2
    · exact key u v w huv huw hvw (lt_trans huv2 hvw2) hvw2
    · exact key u w v huw huv hvw.symm huv2 hwv2
  · rcases lt_or_gt_of_ne hne_uw with huw2 | hwu2
    · exact key v u w huv.symm hvw huw (lt_trans hvu2 huw2) huw2
    · exact key v w u hvw huv.symm huw.symm hvu2 hwu2

private lemma hajnalGraph_no_indep_omega1_sq {enum : W.{u} → Target.{u}}
    (henum : Function.Surjective enum) {X : Set (W.{u} ×ₗ W.{u})}
    (hindep : (hajnalGraph enum)ᶜ.IsClique X) :
    typeLT X ≠ (ω_ 1) ^ (2 : ℕ) := by
  intro htype
  set S : Set W.{u} := { α : W.{u} | ¬ ({ β : W.{u} | toLex (α, β) ∈ X }).Countable }
  have hSnc : ¬ S.Countable := uncountable_rows_of_typeLT_eq_omega1_sq htype
  have hSne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hSnc (h ▸ Set.countable_empty)
  obtain ⟨α₀, hα₀⟩ := hSne
  have build_step : ∀ (bound : W.{u}),
      ∃ (a : W.{u}) (b : ℕ → W.{u}) (u : W.{u}),
        a ∈ S ∧ bound < a ∧
        Function.Injective b ∧
        (∀ k, toLex (a, b k) ∈ X) ∧
        (∀ k, a < b k) ∧
        (∀ k, b k < u) := by
    intro bound
    obtain ⟨a, haS, hba⟩ := exists_mem_gt_of_not_countable hSnc bound
    have hcol_gt : ¬ ({ β : W.{u} | toLex (a, β) ∈ X ∧ a < β }).Countable := by
      intro hc
      have hsub : { β : W.{u} | toLex (a, β) ∈ X } ⊆
          { β : W.{u} | β ≤ a } ∪ { β : W.{u} | toLex (a, β) ∈ X ∧ a < β } := by
        intro β hβ
        rcases le_or_gt β a with hle | hgt
        · exact Or.inl hle
        · exact Or.inr ⟨hβ, hgt⟩
      exact haS (((countable_Iic_W a).union hc).mono hsub)
    obtain ⟨b, hbinj, hbmem⟩ := exists_injective_nat_of_not_countable hcol_gt
    obtain ⟨u, hu⟩ := exists_gt_of_countable (Set.countable_range b)
    exact ⟨a, b, u, haS, hba, hbinj, fun k => (hbmem k).1, fun k => (hbmem k).2,
      fun k => hu (b k) ⟨k, rfl⟩⟩
  let recData : ℕ → { p : W.{u} × (ℕ → W.{u}) × W.{u} //
      p.1 ∈ S ∧ Function.Injective p.2.1 ∧
      (∀ k, toLex (p.1, p.2.1 k) ∈ X) ∧ (∀ k, p.1 < p.2.1 k) ∧ (∀ k, p.2.1 k < p.2.2) } :=
    Nat.rec
      (let h := build_step α₀
       let a := Classical.choose h
       let b := Classical.choose (Classical.choose_spec h)
       let u := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
       let hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
       ⟨(a, b, u), hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
      (fun _ prev =>
       let h := build_step prev.1.2.2
       let a := Classical.choose h
       let b := Classical.choose (Classical.choose_spec h)
       let u := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
       let hs := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
       ⟨(a, b, u), hs.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩)
  have hrec0 : α₀ < (recData 0).1.1 := by
    change α₀ < Classical.choose (build_step α₀)
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_step α₀)))).2.1
  have hrec_succ : ∀ m, (recData m).1.2.2 < (recData (m + 1)).1.1 := by
    intro m
    change (recData m).1.2.2 < Classical.choose (build_step (recData m).1.2.2)
    exact (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (build_step (recData m).1.2.2)))).2.1
  let t : Target.{u} := (fun m => (recData m).1.1, fun m => (recData m).1.2.1)
  have ht_step : ∀ m k, t.2 m k < t.1 (m + 1) :=
    fun m k => lt_trans ((recData m).2.2.2.2.2 k) (hrec_succ m)
  have ht_mono : StrictMono t.1 :=
    strictMono_nat_of_lt_succ fun m => lt_trans ((recData m).2.2.2.2.1 0) (ht_step m 0)
  obtain ⟨ξ, hξ⟩ := henum t
  let Bset : Set W.{u} := {ξ, α₀} ∪ Set.range t.1 ∪ ⋃ m : ℕ, Set.range (t.2 m)
  have hBc : Bset.Countable := by
    refine ((Set.to_countable ({ξ, α₀} : Set W.{u})).union (Set.countable_range t.1)).union ?_
    exact Set.countable_iUnion fun m => Set.countable_range (t.2 m)
  obtain ⟨B, hB⟩ := exists_gt_of_countable hBc
  obtain ⟨β₀, hβ₀X, hB_lt⟩ := exists_mem_gt_of_not_countable hα₀ B
  have hξ_lt : ξ < β₀ := lt_trans (hB ξ (Or.inl (Or.inl (Or.inl rfl)))) hB_lt
  have hval_t : Valid t α₀ β₀ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      exact lt_of_lt_of_le hrec0 (ht_mono.monotone (Nat.zero_le m))
    · intro m
      exact lt_trans (hB (t.1 m) (Or.inl (Or.inr ⟨m, rfl⟩))) hB_lt
    · intro m k
      exact (recData m).2.2.2.2.1 k
    · intro m k
      exact lt_trans (hB (t.2 m k) (Or.inr (Set.mem_iUnion.mpr ⟨m, k, rfl⟩))) hB_lt
    · intro m
      exact (recData m).2.2.1
    · exact ht_step
  have hval : Valid (enum ξ) α₀ β₀ := hξ.symm ▸ hval_t
  obtain ⟨m, k, hmem⟩ := Nminus_hits enum α₀ β₀ ξ hξ_lt hval
  rw [hξ] at hmem
  have hmemX : toLex (t.1 m, t.2 m k) ∈ X := (recData m).2.2.2.1 k
  have hlt_snd : t.2 m k < β₀ := hval_t.2.2.2.1 m k
  have hne : toLex (α₀, β₀) ≠ toLex (t.1 m, t.2 m k) := by
    intro heq
    have := congrArg (fun p : W.{u} ×ₗ W.{u} => (ofLex p).2) heq
    dsimp at this
    exact ne_of_gt hlt_snd this
  have hadj : (hajnalGraph enum).Adj (toLex (α₀, β₀)) (toLex (t.1 m, t.2 m k)) :=
    Or.inl ⟨hlt_snd, hmem⟩
  have hnotadj : ((hajnalGraph enum)ᶜ).Adj (toLex (α₀, β₀)) (toLex (t.1 m, t.2 m k)) :=
    hindep hβ₀X hmemX hne
  exact hnotadj.2 hadj

private lemma ordinalRamsey_mono_blue {α β γ γ' : Ordinal.{u}}
    (h : OrdinalRamsey α β γ) (hγ : γ' ≤ γ) :
    OrdinalRamsey α β γ' := by
  intro red blue hCompl
  obtain (⟨s, hred, htype⟩ | ⟨s, hblue, htype⟩) := h red blue hCompl
  · exact Or.inl ⟨s, hred, htype⟩
  · rw [← Ordinal.type_toType γ'] at hγ
    obtain ⟨g⟩ := Ordinal.type_le_iff'.mp (htype ▸ hγ)
    let t : Set α.ToType := Set.range (Subtype.val ∘ g)
    refine Or.inr ⟨t, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      exact hblue (g a).2 (g b).2 hne
    · let f : ((· < ·) : γ'.ToType → γ'.ToType → Prop) ↪r ((· < ·) : t → t → Prop) :=
        { toFun := fun x => ⟨(g x).1, x, rfl⟩
          inj' := fun a b hab => g.injective (Subtype.ext (congrArg (Subtype.val : t → _) hab))
          map_rel_iff' := fun {a b} => g.map_rel_iff }
      have hsurj : Function.Surjective f := by
        rintro ⟨_, a, rfl⟩
        exact ⟨a, rfl⟩
      let e : ((· < ·) : γ'.ToType → γ'.ToType → Prop) ≃r ((· < ·) : t → t → Prop) :=
        RelIso.ofSurjective f hsurj
      have htype_t : typeLT t = Ordinal.type ((· < ·) : γ'.ToType → γ'.ToType → Prop) :=
        (Ordinal.type_eq.mpr ⟨e⟩).symm
      rw [htype_t, Ordinal.type_toType]

end HajnalProof

namespace erdos_1169.variants

/--
**Hajnal (1971), assuming CH.** Under the Continuum Hypothesis,
$\omega_1^2 \not\to (\omega_1^2, k)^2$ holds for every finite $k \ge 3$.
-/
theorem hajnal_under_ch (hCH : 𝔠 = ℵ_ 1) :
    ∀ k : ℕ, 3 ≤ k → ¬ OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (k : Ordinal) := by
  intro k hk hRam
  have hRam3 : OrdinalRamsey ((ω_ 1) ^ (2 : ℕ)) ((ω_ 1) ^ (2 : ℕ)) (3 : Ordinal) :=
    ordinalRamsey_mono_blue hRam (Nat.cast_le.mpr hk)
  obtain ⟨enum, henum⟩ := exists_surjective_enum hCH
  have htype_eq : Ordinal.type ((· < ·) : ((ω_ 1) ^ (2 : ℕ)).ToType →
      ((ω_ 1) ^ (2 : ℕ)).ToType → Prop) =
      Ordinal.type ((· < ·) : W ×ₗ W → W ×ₗ W → Prop) := by
    rw [Ordinal.type_toType, type_W_lex_W]
  obtain ⟨iso⟩ := Ordinal.type_eq.mp htype_eq
  let e : ((ω_ 1) ^ (2 : ℕ)).ToType ≃o W ×ₗ W :=
    OrderIso.ofRelIsoLT iso
  let blue : SimpleGraph ((ω_ 1) ^ (2 : ℕ)).ToType :=
    (hajnalGraph enum).comap e
  let red : SimpleGraph ((ω_ 1) ^ (2 : ℕ)).ToType := blueᶜ
  have hcompl : IsCompl red blue := isCompl_compl.symm
  rcases hRam3 red blue hcompl with ⟨s, hred, htype⟩ | ⟨s, hblue, htype⟩
  · let X : Set (W ×ₗ W) := e '' s
    have hXindep : (hajnalGraph enum)ᶜ.IsClique X := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
      have hab : a ≠ b := fun h => hne (congrArg e h)
      have hr := hred ha hb hab
      exact ⟨hne, hr.2⟩
    have hXtype : typeLT X = (ω_ 1) ^ (2 : ℕ) := by
      let f : ((· < ·) : s → s → Prop) ↪r ((· < ·) : X → X → Prop) :=
        { toFun := fun x => ⟨e x.1, x.1, x.2, rfl⟩
          inj' := fun a b hab => Subtype.ext (e.injective (congrArg Subtype.val hab))
          map_rel_iff' := fun {a b} => e.lt_iff_lt }
      have hsurj : Function.Surjective f := by
        rintro ⟨_, a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      have h1 : typeLT s = typeLT X := Ordinal.type_eq.mpr ⟨RelIso.ofSurjective f hsurj⟩
      rw [← h1, htype]
    exact hajnalGraph_no_indep_omega1_sq henum hXindep hXtype
  · have hcard : #s = 3 := by
      have h1 : (typeLT s).card = (3 : Ordinal).card := congrArg Ordinal.card htype
      rw [Ordinal.card_type] at h1
      simpa using h1
    have hfin : s.Finite := by
      rw [← Cardinal.lt_aleph0_iff_set_finite, hcard]
      exact Cardinal.natCast_lt_aleph0 (n := 3)
    let sf : Finset ((ω_ 1) ^ (2 : ℕ)).ToType := hfin.toFinset
    have hsf_card : sf.card = 3 := by
      have h1 : (sf.card : Cardinal) = #s := by
        rw [← Cardinal.mk_coe_finset]
        exact Cardinal.mk_congr (Equiv.subtypeEquivRight fun x => hfin.mem_toFinset)
      rw [hcard] at h1
      exact_mod_cast h1
    let tf : Finset (W ×ₗ W) := sf.image e
    have htf_card : tf.card = 3 := by
      rw [Finset.card_image_of_injective _ e.injective, hsf_card]
    have htf_clique : (hajnalGraph enum).IsNClique 3 tf := by
      refine ⟨?_, htf_card⟩
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg e h)
      exact hblue (hfin.mem_toFinset.mp ha) (hfin.mem_toFinset.mp hb) hab
    exact hajnalGraph_cliqueFree_three enum tf htf_clique

end erdos_1169.variants

end Erdos1169
