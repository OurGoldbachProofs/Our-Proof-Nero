import Q484.Signed.DirectionAnalytic
import Q484.Signed.Integration

namespace Q484.Signed
open Module PowerSeries
noncomputable section

variable {L : Type*} [Field L]

/-- Divide each eigencomponent by its Frobenius factor and interpolate at
the two marked slopes 0 and 1 to recover the determinant and its increment. -/
def rootPR (α β : L) (ρ v : Fin 2 → L) (u : Bool) : L :=
  let w := fun j => v j / (1 - ρ j) ^ 2
  let y := (w 0 - w 1) / (ρ 0 - ρ 1)
  if u then -β * y else w 0 + (α - ρ 0) * y

theorem rootPR_eval (α β : L) (ρ v : Fin 2 → L) (hne : ρ 0 ≠ ρ 1)
    (hu : ∀ i, 1 - ρ i ≠ 0) (a x y : L)
    (hv : ∀ i, v i = a * ((1 - ρ i)^2 * (x + ρ i * y))) (u : Bool) :
    rootPR α β ρ v u = a * (if u then -β * y else x + α * y) := by
  have hw (i : Fin 2) : v i / (1 - ρ i)^2 = a * (x + ρ i * y) := by
    rw [div_eq_iff (pow_ne_zero 2 (hu i)), hv]
    ring
  have hy : (a * (x + ρ 0 * y) - a * (x + ρ 1 * y)) / (ρ 0 - ρ 1) = a * y := by
    rw [div_eq_iff (sub_ne_zero.mpr hne)]
    ring
  cases u <;> simp only [rootPR, hw, hy, Bool.false_eq_true, ↓reduceIte] <;> ring

variable {K E κ ν : Type*} [Field K] [Algebra K L] [CharZero L]
  [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem rootPR_factors_ne (P b : K) (ρ : Fin 2 → L)
    (hd : P + 1 - b ≠ 0)
    (he : ∀ i, algebraMap K L b * ρ i - algebraMap K L P * ρ i ^ 2 = 1) :
    ∀ i, 1 - ρ i ≠ 0 := by
  intro i h
  have e := he i
  rw [← sub_eq_zero.mp h, one_pow, mul_one, mul_one] at e
  apply (map_ne_zero_iff _ (algebraMap K L).injective).mpr hd
  rw [map_sub, map_add, map_one]
  linear_combination -e

theorem rootPR_arithmetic_ne (Y : Fin 2 → PowerSeries L) (r : ℕ)
    (α β t s x y : L) (ρ : Fin 2 → L) (R : Bool → L)
    (ht : t ≠ 0) (hs : s ≠ 0) (hR : R ≠ 0)
    (hne : ρ 0 ≠ ρ 1) (hu : ∀ i, 1 - ρ i ≠ 0)
    (h0 : x + y * α = t * R false) (h1 : x + y * (α - β) = t * (R false + R true))
    (lead : ∀ j, coeff r (Y j) = s * ((1 - ρ j)^2 * (x + ρ j * y))) :
    signedRowCoeff r Y ≠ 0 := by
  intro hz
  have hxy (i : Fin 2) : x + ρ i * y = 0 := by
    have e : coeff r (Y i) = 0 := congrFun hz i
    rw [lead] at e
    exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hs)).resolve_left (pow_ne_zero 2 (hu i))
  have hy : y = 0 := by
    apply (mul_eq_zero.mp (show (ρ 0 - ρ 1) * y = 0 by
      linear_combination hxy 0 - hxy 1)).resolve_left (sub_ne_zero.mpr hne)
  have hx : x = 0 := by simpa [hy] using hxy 0
  apply hR
  funext u
  have hf : R false = 0 := (mul_eq_zero.mp (by simpa [hx, hy] using h0.symm :
    t * R false = 0)).resolve_left ht
  cases u
  · exact hf
  · exact (mul_eq_zero.mp (by simpa [hx, hy, hf] using h1.symm :
      t * R true = 0)).resolve_left ht

theorem direction_root_pr
    (q : E →ₗ[ℚ] L) (H : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, H x y = H y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries q H hs b))
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ν ℚ (⊤ : Submodule ℚ E))
    (Y z roots : Fin 2 → PowerSeries L) {h g : PowerSeries L} {δ : L}
    (hh : h ≠ 0) (arith : ∀ j, Y j * h = z j * g) (recip : ∀ j, z j = C δ * roots j)
    (r : ℕ) (low : ∀ k < r, signedRowCoeff k Y = 0) (hE : (⊤ : Submodule ℚ E) ≠ ⊥)
    (α β t : K) (s x y : L) (ρ : Fin 2 → L) (ht : t ≠ 0) (hn : s ≠ 0)
    (hne : ρ 0 ≠ ρ 1) (hu : ∀ i, 1 - ρ i ≠ 0)
    (pair : ∀ k : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L k) =
      algebraMap K L t * (basisPR q H d false + algebraMap K L k * basisPR q H d true))
    (lead : ∀ j, coeff r (Y j) = s * ((1 - ρ j)^2 * (x + ρ j * y))) :
    ∃ m : ℕ, (∀ k < m, signedRowCoeff k roots = 0) ∧ signedRowCoeff m roots ≠ 0 ∧
      let corrected := rootPR (algebraMap K L α) (algebraMap K L β) ρ (signedRowCoeff m roots)
      (∃ a : L, a ≠ 0 ∧ corrected = a • basisPR q H d) ∧
      ((∃ a : L, a ≠ 0 ∧ ∀ u, basisPR q H c u = a * corrected u) ↔ U = ⊤) := by
  have cross (j : Fin 2) : Y j * h = roots j * (C δ * g) := by
    rw [arith, recip]
    ring
  have h0 := pair 0
  have h1 := pair 1
  simp only [map_zero, map_one, mul_zero, sub_zero, zero_mul, add_zero, mul_one, one_mul] at h0 h1
  have hY := rootPR_arithmetic_ne Y r (algebraMap K L α) (algebraMap K L β)
    (algebraMap K L t) s x y ρ (basisPR q H d)
    ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ht) hn (basisPR_ne_zero q H hs b hi d hE)
    hne hu h0 h1 lead
  obtain ⟨m, hm, hm'⟩ := direction_analytic_initial Y roots hh cross r hY
  obtain ⟨v, hv, he⟩ := direction_initial_scale Y roots hh cross r m low hm hY hm'
  refine ⟨m, hm, hm', ?_⟩
  intro corrected
  have hl (i : Fin 2) : signedRowCoeff m roots i = v * s * ((1 - ρ i)^2 * (x + ρ i * y)) := by
    rw [he, Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact congrArg (v * ·) (lead i)
  have hscale : corrected = (v * s * algebraMap K L t) • basisPR q H d := by
    funext u
    unfold corrected
    rw [rootPR_eval _ _ _ _ hne hu _ _ _ hl, Pi.smul_apply, smul_eq_mul, mul_assoc (v * s)]
    apply congrArg (v * s * ·)
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      linear_combination h0
    · simp only [↓reduceIte]
      linear_combination h1 - h0
  have ha := mul_ne_zero (mul_ne_zero hv hn) ((map_ne_zero_iff _ (algebraMap K L).injective).mpr ht)
  refine ⟨⟨_, ha, hscale⟩, ?_⟩
  rw [← basisPR_projective_iff q H hs b hi c d, hscale]
  constructor
  · rintro ⟨a, ha', he'⟩
    refine ⟨_, mul_ne_zero ha' ha, fun u => ?_⟩
    rw [he' u, Pi.smul_apply, smul_eq_mul, mul_assoc a (v * s * algebraMap K L t)]
  · rintro ⟨a, ha', he'⟩
    refine ⟨_, div_ne_zero ha' ha, fun u => ?_⟩
    rw [he' u, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ ha]

end
end Q484.Signed
