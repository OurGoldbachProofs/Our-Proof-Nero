import Q484.Smooth.JetWord
import Q484.Smooth.JetLayers

namespace Q484.Smooth
open Matrix

variable {d J T : ℕ} {I : Type*} [Fintype I]

/-- All derivative words of bounded length have errors in the same
terminal rows. The weights may depend on the column and on the word. -/
theorem jetCorrectionRank {W : Type*} (s : Finset W) (w : W → List (Fin d))
    (hw : ∀ k ∈ s, (w k).length ≤ T) (z : I → Fin d → ℂ) (c : W → I → ℂ)
    (hd : 0 < d) :
    let A : Matrix (JetIndex d J) I ℂ := Matrix.of fun a i =>
      ∑ k ∈ s, c k i * ((((w k).map (jetPartial ℂ J)).prod *ᵥ multiJetColumn J (z i)) a -
        ((w k).map (z i)).prod * multiJetColumn J (z i) a)
    J * A.rank ≤ d * T * Fintype.card (JetIndex d J) := by
  classical
  intro A
  let E := jetIndices d J \ jetIndices d (J-T)
  let L : Matrix (JetIndex d J) (↥E) ℂ :=
    Matrix.of fun a e => if a.val = e.val then 1 else 0
  let R : Matrix (↥E) I ℂ := Matrix.of fun e i =>
    A ⟨e.val, by
      have h := (Finset.mem_sdiff.mp e.property).1
      rwa [mem_jetIndices] at h⟩ i
  have hA : A = L * R := by
    ext a i : 1
    rw [Matrix.mul_apply]
    by_cases h : a.val ∈ E
    · rw [Finset.sum_eq_single (⟨a.val,h⟩ : ↥E)]
      · simp [L,R]
      · intro e _ he
        have hn : a.val ≠ e.val := fun eq => he (Subtype.ext eq.symm)
        simp [L,hn]
      · simp
    · have ha : jetDegree a.val < J-T := by
        by_contra h'
        exact h (Finset.mem_sdiff.mpr ⟨by rw [mem_jetIndices]; exact a.property,
          fun hh => h' (by rwa [mem_jetIndices] at hh)⟩)
      have hz : A a i = 0 := by
        simp only [A, Matrix.of_apply]
        apply Finset.sum_eq_zero
        intro k hk
        have ht := hw k hk
        rw [jetWord_column, if_pos (by omega), sub_self, mul_zero]
      rw [hz]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      have hn : a.val ≠ e.val := fun eq => h (eq.symm ▸ e.property)
      simp [L,hn]
  have hr : A.rank ≤ E.card := by
    rw [hA]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  rw [← jetIndices_card_eq]
  exact (Nat.mul_le_mul_left J hr).trans (jet_terminal_ratio d J T hd)

end Q484.Smooth

