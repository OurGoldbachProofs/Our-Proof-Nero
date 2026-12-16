import Q484.Smooth.MultiJet

namespace Q484.Smooth

open Matrix

variable {d J : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The same terminal rows are lost for all words of a given length. -/
theorem jetWord_column (z : Fin d → K) (w : List (Fin d)) (a : JetIndex d J) :
    ((w.map (jetPartial K J)).prod *ᵥ multiJetColumn J z) a =
      if jetDegree a.val + w.length < J then
        (w.map z).prod * multiJetColumn J z a else 0 := by
  induction w generalizing a with
  | nil => simp [a.property]
  | cons k w ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec,
      List.length_cons, List.map_cons, List.prod_cons]
    have step :
        (jetPartial K J k *ᵥ ((w.map (jetPartial K J)).prod *ᵥ multiJetColumn J z)) a =
        (if jetDegree a.val + (w.length + 1) < J then (w.map z).prod else 0) *
          (jetPartial K J k *ᵥ multiJetColumn J z) a := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.mul_sum]
      change jetPartial K J k a b *
        ((w.map (jetPartial K J)).prod *ᵥ multiJetColumn J z) b = _
      rw [ih b]
      by_cases hb : b.val = jetRaise a.val k
      · have hdeg : jetDegree b.val + w.length = jetDegree a.val + (w.length + 1) := by
          rw [hb, jetDegree_raise]
          omega
        rw [hdeg]
        split <;> ring
      · simp [jetPartial, hb]
    rw [step, jetPartial_column]
    by_cases h : jetDegree a.val + (w.length + 1) < J
    · have h1 : jetDegree a.val + 1 < J := by omega
      simp only [h, h1, ite_true]
      ring
    · simp [h]

end Q484.Smooth
