import Q484.TraceNext.DirectionEuclidean

namespace Q484.TraceNext
open Q484.MovingCompare Q484.Stopping

/-- For a polynomial bound H on the ambient target, the chosen
coefficients have the explicit polynomial bound w! H^w. -/
theorem directionPolynomial {ι : Type} [Fintype ι] {w : ℕ}
    {W : Submodule ℚ (ι → ℚ)} (basis : Module.Basis (Fin w) ℤ (lattice W))
    (x : EuclideanSpace ℂ ι) (v : Fin w → ℂ) {δ H : ℝ}
    (hH : 1 ≤ H) (hb : ∀ j, ‖(basis j).val‖ ≤ H)
    (hx : ∀ i, ‖x i‖ + δ ≤ H)
    (he : ∀ i, ‖x i - ∑ j, ((basis j).val i : ℂ)*v j‖ ≤ δ) :
    ∀ j, ‖v j‖ ≤ (w.factorial : ℝ) * H^w := by
  let A := Matrix.of fun i j => (basis j).val i
  obtain ⟨B,hBA⟩ := directionLeftInverse basis A (fun _ _ => rfl)
  obtain ⟨f,hf⟩ := target_minor A B hBA
  refine target_cramer _ hf v hH ?_ ?_
  · intro i j
    change ‖((basis j).val (f i) : ℂ)‖ ≤ H
    rw [Complex.norm_intCast]
    have h := (norm_le_pi_norm (basis j).val (f i)).trans (hb j)
    rw [Int.norm_eq_abs] at h
    exact h
  · intro i
    let y := ∑ j, ((basis j).val (f i) : ℂ) * v j
    change ‖y‖ ≤ H
    calc
      _ = ‖x (f i) - (x (f i) - y)‖ := by rw [sub_sub_cancel]
      _ ≤ H := (norm_sub_le _ _).trans ((add_le_add le_rfl (he (f i))).trans (hx (f i)))

/-- The unused nodes are counted as well. For fixed c and k the
number of frequencies and hence the number of pairs is polynomial. -/
theorem directionCard {m N d w k c : ℕ} (q : Fin w → ℕ) (a : Fin w)
    (hm : 1 ≤ m) (hN : N = m ^ k) (hw : w ≤ c)
    (ht : Q484.Compression.tileRows d (∏ i, q i) ≤ m ^ c)
    (hq : ∀ i, q i ≤ m ^ c) :
    (Q484.Compression.gridFrequencySet N d q a).card ≤ m ^ (c + (k+c)*c) := by
  rw [Q484.Compression.gridFrequencySet_card, pow_add m c, pow_mul]
  refine Nat.mul_le_mul ht ?_
  have hside (i : Fin w) : N * q i ≤ m ^ (k+c) := by
    rw [hN,pow_add]
    exact Nat.mul_le_mul_left _ (hq i)
  have hprod : (∏ i, N * q i) ≤ (m ^ (k+c)) ^ w := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (Finset.prod_le_prod (s := Finset.univ) (fun i _ => hside i))
  exact hprod.trans (pow_le_pow_right₀ (one_le_pow₀ hm) hw)

end Q484.TraceNext

