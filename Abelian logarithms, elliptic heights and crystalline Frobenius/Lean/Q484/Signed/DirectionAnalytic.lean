import Q484.Signed.DirectionPR
import Q484.Signed.Vector

namespace Q484.Signed
open PowerSeries Module

variable {L : Type*} [Field L]

private theorem initial_product (f g : PowerSeries L) (r m : ℕ)
    (hf : ∀ i < r, coeff i f = 0) (hg : ∀ j < m, coeff j g = 0) :
    coeff (r + m) (f * g) = coeff r f * coeff m g := by
  have hm : (r, m) ∈ Finset.HasAntidiagonal.antidiagonal (r + m) := by simp
  rw [coeff_mul, Finset.sum_eq_single_of_mem (r, m) hm]
  rintro ⟨i, j⟩ hij hne
  have he : i + j = r + m := by simpa using hij
  by_cases h : i < r
  · exact mul_eq_zero_of_left (hf i h) _
  · have hj : j < m := by
      by_contra! hh
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact mul_eq_zero_of_right _ (hg j hj)

/-- Common Laurent scaling preserves the initial direction, even when some
coordinates vanish in the initial degree. -/
theorem direction_initial_scale {ι : Type*} (Y z : ι → PowerSeries L)
    {h g : PowerSeries L} (hh : h ≠ 0) (cross : ∀ i, Y i * h = z i * g)
    (r m : ℕ) (lowY : ∀ k < r, signedRowCoeff k Y = 0)
    (lowZ : ∀ k < m, signedRowCoeff k z = 0)
    (hY : signedRowCoeff r Y ≠ 0) (hz : signedRowCoeff m z ≠ 0) :
    ∃ a : L, a ≠ 0 ∧ signedRowCoeff m z = a • signedRowCoeff r Y := by
  have hc (i j : ι) : Y i * z j = Y j * z i := by
    apply mul_right_cancel₀ hh
    rw [mul_right_comm (Y i), mul_right_comm (Y j), cross, cross]
    ring
  have he (i j : ι) : signedRowCoeff r Y i * signedRowCoeff m z j =
      signedRowCoeff r Y j * signedRowCoeff m z i := by
    have h := congrArg (coeff (R := L) (r + m)) (hc i j)
    rw [initial_product _ _ r m (fun k hk => congrFun (lowY k hk) i)
      (fun k hk => congrFun (lowZ k hk) j),
      initial_product _ _ r m (fun k hk => congrFun (lowY k hk) j)
      (fun k hk => congrFun (lowZ k hk) i)] at h
    exact h
  obtain ⟨i, hi⟩ : ∃ i, signedRowCoeff r Y i ≠ 0 := by
    by_contra! h
    exact hY (funext h)
  have eq : signedRowCoeff m z = (signedRowCoeff m z i / signedRowCoeff r Y i) •
      signedRowCoeff r Y := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi,
      mul_comm, he i j, mul_comm]
  refine ⟨_, ?_, eq⟩
  intro h
  exact hz (eq.trans (by rw [h, zero_smul]))

theorem direction_analytic_initial {ι : Type*} (Y z : ι → PowerSeries L)
    {h g : PowerSeries L} (hh : h ≠ 0) (cross : ∀ i, Y i * h = z i * g)
    (r : ℕ) (hY : signedRowCoeff r Y ≠ 0) :
    ∃ m : ℕ, (∀ k < m, signedRowCoeff k z = 0) ∧ signedRowCoeff m z ≠ 0 := by
  classical
  have hex : ∃ m : ℕ, signedRowCoeff m z ≠ 0 := by
    by_contra! hzero
    apply hY
    funext i
    have hzi : z i = 0 := by
      apply PowerSeries.ext
      intro n
      rw [map_zero]
      exact congrFun (hzero n) i
    have hyi := cross i
    rw [hzi, zero_mul] at hyi
    change coeff r (Y i) = 0
    rw [(mul_eq_zero.mp hyi).resolve_right hh, map_zero]
  exact ⟨Nat.find hex, fun _ hk => not_ne_iff.mp (Nat.find_min hex hk), Nat.find_spec hex⟩

variable {E κ ν : Type*} [CharZero L] [AddCommGroup E] [Module ℚ E]
  [FiniteDimensional ℚ E] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- §8.2. The arithmetic leading-term input is in the forward Frobenius
normalization. The corrected analytic direction recognizes the full space. -/
theorem direction_analytic_iff
    (q : E →ₗ[ℚ] L) (H : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, H x y = H y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries q H hs b))
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ν ℚ (⊤ : Submodule ℚ E))
    (φ : Module.End L (Bool → L)) (w : (Module.End L (Bool → L))ˣ) (hw : ↑w = 1 - φ)
    (Y z : Bool → PowerSeries L) {h g : PowerSeries L}
    (hh : h ≠ 0) (cross : ∀ i, Y i * h = z i * g)
    (r m : ℕ) (lowY : ∀ k < r, signedRowCoeff k Y = 0)
    (lowZ : ∀ k < m, signedRowCoeff k z = 0)
    (hY : signedRowCoeff r Y ≠ 0) (hz : signedRowCoeff m z ≠ 0)
    {a : L} (ha : a ≠ 0)
    (ac : signedRowCoeff r Y = a • ((1 - φ) ^ 2 : Module.End L (Bool → L)) (basisPR q H d)) :
    let corrected := (↑((w ^ 2)⁻¹) : Module.End L (Bool → L)) (signedRowCoeff m z)
    (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR q H d) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ u, basisPR q H c u = t * corrected u) ↔ U = ⊤) := by
  intro corrected
  obtain ⟨v, hv, he⟩ := direction_initial_scale Y z hh cross r m lowY lowZ hY hz
  have hscale : corrected = (v * a) • basisPR q H d := by
    unfold corrected
    rw [he, ac, ← hw, ← Units.val_pow_eq_pow_val, map_smul, map_smul,
      ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, smul_smul]
  refine ⟨⟨_, mul_ne_zero hv ha, hscale⟩, ?_⟩
  rw [← basisPR_projective_iff q H hs b hi c d, hscale]
  constructor
  · rintro ⟨t, ht, ht'⟩
    refine ⟨t * (v * a), mul_ne_zero ht (mul_ne_zero hv ha), fun u => ?_⟩
    rw [ht' u, Pi.smul_apply, smul_eq_mul, mul_assoc t (v * a)]
  · rintro ⟨t, ht, ht'⟩
    refine ⟨t / (v * a), div_ne_zero ht (mul_ne_zero hv ha), fun u => ?_⟩
    rw [ht' u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hv ha)]

end Q484.Signed
