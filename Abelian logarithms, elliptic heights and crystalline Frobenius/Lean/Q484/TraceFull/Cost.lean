import Q484.Local.EnvelopeIdeal
import Q484.Tensor.ActualCost
import Q484.Readout.PowerDisc

namespace Q484.TraceFull
open NumberField Module Q484.Readout Q484.Local Q484.Smooth Q484.Tensor

/-- At a single grid node the denominator contribution is multiplied by the
tensor degree. The dyadic shift is imposed once, after taking products. -/
theorem sample_disc_bound {F J K : Type} [Field F] [NumberField F]
    [Fintype J] [Fintype K] (q t : ℕ) (base : J → F) (A : K → F)
    (x : K → Fin t → J) (hx : ∀ k, A k = ∏ i, base (x k i))
    {H : ℝ} (env : jointEnvelope (fun z => ∃ j, base j = z) H)
    (ha : ∃ k, A k ≠ 0) :
    discCost (shiftFraction q A ha) ≤
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (H / Real.log 2) := by
  obtain ⟨G,hG,hn,hclear⟩ := jointEnvelope.ideal env
  -- Adjoining the unit also covers the empty tensor product.
  let M : Matrix (Option J) Unit F := Matrix.of fun j _ => j.elim 1 base
  have hM : ∃ j : Option J × Unit, M j.1 j.2 ≠ 0 := ⟨(none, ()), one_ne_zero⟩
  have clears : ∀ i j, IdealClears G (M i j) := by
    intro i j
    cases i with
    | none =>
      change IdealClears G (1 : F)
      exact fun a _ => ⟨a, mul_one _⟩
    | some i => exact hclear (base i) ⟨i, rfl⟩
  refine (power_discCost q t (fun j : Option J × Unit => M j.1 j.2) A
    (fun k i => (some (x k i), ())) hx hM ha).trans ?_
  refine actualSingleCost G hG M clears q t _ ?_ hM
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t))
  rw [Real.logb, div_right_comm]
  exact div_le_div_of_nonneg_right hn (Real.log_nonneg (by norm_num))

/-- The grid quantifiers match the input of smallDiscJetTrace. -/
theorem grid_disc_bound {F U V N : Type} [Field F] [NumberField F]
    [Fintype U] [Fintype V] (q t : ℕ) (places : Finset (Ideal (RingOfIntegers F)))
    (M : ↥places → N → Matrix U V F)
    (T : Ideal (RingOfIntegers F) → N → (Fin t → U) × (Fin t → V) → F)
    (H : ↥places → N → ℝ) (cost : ℝ)
    (env : ∀ v n, jointEnvelope (fun z => ∃ i j, M v n i j = z) (H v n))
    (ht : ∀ (v : ↥places) n r c, T v.val n (r,c) = ∏ i, M v n (r i) (c i))
    (budget : ∀ v n, Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (H v n / Real.log 2) ≤ cost) :
    ∀ v ∈ places, ∀ n, ∀ ha : ∃ j, T v n j ≠ 0,
      discCost (shiftFraction q (T v n) ha) ≤ cost := by
  intro v hv n ha
  let w : ↥places := ⟨v, hv⟩
  refine (sample_disc_bound q t (fun j : U × V => M w n j.1 j.2) (T v n)
    (fun j i => (j.1 i, j.2 i)) (fun j => ht w n j.1 j.2)
    (H := H w n) ?_ ha).trans (budget w n)
  simpa only [Prod.exists] using env w n

end Q484.TraceFull
