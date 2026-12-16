import Q484.Smooth.TensorLayers
import Q484.Smooth.TensorJet

namespace Q484.Smooth
open Matrix
open scoped Classical

theorem tensorJetCorrection {R I W : Type*} [Fintype R] [Fintype I]
    {d J T : ℕ} (s : Finset W) (w : W → R → List (Fin d))
    (hw : ∀ k ∈ s, ∀ r, (w k r).length ≤ T)
    (z : I → R → Fin d → ℂ) (c : W → I → ℂ) (hd : 0 < d) :
    let A : Matrix (R → JetIndex d J) I ℂ := Matrix.of fun a i =>
      ∑ k ∈ s, c k i * ((tensorJetWord ℂ J (w k) *ᵥ tensorJetColumn J (z i)) a -
        (∏ r, ((w k r).map (z i r)).prod) * tensorJetColumn J (z i) a)
    J * A.rank ≤ Fintype.card R * d * T * Fintype.card (R → JetIndex d J) := by
  classical
  intro A
  let E := tensorBad R d J T
  let L : Matrix (R → JetIndex d J) (↥E) ℂ :=
    Matrix.of fun a e => if a = e.val then 1 else 0
  let B : Matrix (↥E) I ℂ := Matrix.of fun e i => A e.val i
  have he : A = L * B := by
    ext a i : 1
    rw [Matrix.mul_apply]
    by_cases h : a ∈ E
    · rw [Finset.sum_eq_single (⟨a,h⟩ : ↥E)]
      · simp [L,B]
      · intro e _ he
        have hn : a ≠ e.val := fun eq => he (Subtype.ext eq.symm)
        simp [L,hn]
      · simp
    · have hz : A a i = 0 := by
        simp only [A, Matrix.of_apply]
        apply Finset.sum_eq_zero
        intro k hk
        have ht : ∀ r, jetDegree (a r).val + (w k r).length < J :=
          fun r => lt_of_le_of_lt (Nat.add_le_add_left (hw k hk r) _) (tensorBad_compl h r)
        rw [tensorJet_interior _ _ _ ht, sub_self, mul_zero]
      rw [hz]
      symm
      refine Finset.sum_eq_zero fun e _ => ?_
      have hn : a ≠ e.val := fun eq => h (eq.symm ▸ e.property)
      simp [L,hn]
  have hr : A.rank ≤ E.card := by
    rw [he]
    exact (Matrix.rank_mul_le_left L B).trans (by simpa using L.rank_le_card_width)
  exact (Nat.mul_le_mul_left J hr).trans (tensorBad_card R d J T hd)

end Q484.Smooth

