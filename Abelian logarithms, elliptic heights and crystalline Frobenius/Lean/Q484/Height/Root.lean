import Mathlib

namespace Q484.Height

-- Lines 2415–2420. The constant and linear coefficient are independent.
theorem pencil_unique {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a b : L) (hi : AlgebraicIndependent K (fun s : Bool => if s then b else a)) :
    ∃! c : L, a + c*b = 0 ∧ Transcendental K c := by
  have hb : b ≠ 0 := by
    have ht : Transcendental K b := hi.transcendental true
    intro he
    rw [he] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  refine ⟨-a / b, ⟨by rw [div_mul_cancel₀ _ hb, add_neg_cancel], ?_⟩, ?_⟩
  · intro hc
    let S := Algebra.adjoin K ((fun s : Bool => if s then b else a) '' {true})
    have ha : Transcendental S a :=
      hi.transcendental_adjoin (s := {true}) (i := false) (by simp)
    have hmem : b ∈ S := Algebra.subset_adjoin ⟨true, rfl, rfl⟩
    have hbi : IsIntegral S b := isIntegral_algebraMap (R := S) (A := L) (x := ⟨b, hmem⟩)
    have hci : IsIntegral S (-a / b) := hc.isIntegral.tower_top
    apply ha
    have h := (hci.mul hbi).neg
    rw [div_mul_cancel₀ _ hb, neg_neg] at h
    exact h.isAlgebraic
  · intro c hc
    apply (eq_div_iff hb).mpr
    calc
      c * b = a + c * b - a := by ring
      _ = -a := by rw [hc.1, zero_sub]

end Q484.Height
