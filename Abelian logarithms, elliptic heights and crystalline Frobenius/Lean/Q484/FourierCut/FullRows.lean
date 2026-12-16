import Q484.Readout.GridComplete

namespace Q484.FourierCut
open Q484.Readout

theorem exists_fullGrid_bad_union {I : Type} [Fintype I] [DecidableEq I]
    {N : ℕ} [NeZero N] {D : ℝ}
    (s : Option I → Finset (FullGrid I N)) (P : Option I → FullGrid I N → Prop)
    (hs : ∀ a, ((s a).card : ℝ) ≤ D * (Fintype.card (FullGrid I N) : ℝ))
    (hp : ∀ a x, x ∉ s a → P a x) :
    ∃ bad : Finset (FullGrid I N),
      (bad.card : ℝ) ≤ ((Fintype.card I : ℝ) + 1) * D * Fintype.card (FullGrid I N) ∧
      ∀ x, x ∉ bad → ∀ a, P a x := by
  classical
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · calc
      _ ≤ ∑ a : Option I, ((s a).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          (Finset.univ.biUnion s).card ≤ ∑ a : Option I, (s a).card)
      _ ≤ ∑ _a : Option I, D * (Fintype.card (FullGrid I N) : ℝ) :=
        Finset.sum_le_sum fun a _ => hs a
      _ = _ := by simp [Fintype.card_option, mul_assoc]
  · intro x hx a
    exact hp a x fun h => hx (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, h⟩)

end Q484.FourierCut
