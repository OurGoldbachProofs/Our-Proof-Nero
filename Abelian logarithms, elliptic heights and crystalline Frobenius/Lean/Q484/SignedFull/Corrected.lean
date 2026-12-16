import Q484.SignedFull.Projection

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix
variable {L : Type*} [Field L]

noncomputable def correctedPR (p a A B : L) (v : Fin 2 → L) (u : Bool) : L :=
  let F : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / p); 1, a / p]
  let w := ((1 - F)^2)⁻¹ *ᵥ v
  if u then -B * w 1 else w 0 + A * w 1

theorem correctedPR_eq (p a A B : L) (roots : Fin 2 → L) (hp : p ≠ 0)
    (hd : p + 1 - a ≠ 0) (h : ∀ j, roots j ^ 2 - a * roots j + p = 0)
    (hne : roots 0 ≠ roots 1) (Z : Fin 2 → PowerSeries L) (m : ℕ) :
    rootPR A B (fun j => (roots j)⁻¹)
      (signedRowCoeff m (acRootSeries (fun j => (roots j)⁻¹) Z)) =
      correctedPR p a A B (signedRowCoeff m Z) := by
  let F : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / p); 1, a / p]
  have hd' : (1 - F).det = (p + 1 - a)/p := by
    simp [F, Matrix.det_fin_two]
    field_simp
    ring
  have hu : IsUnit (((1 - F)^2).det) := by
    rw [Matrix.det_pow, hd']
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hd hp))
  let v := ((1 - F)^2)⁻¹ *ᵥ signedRowCoeff m Z
  have hv : (1 - F)^2 *ᵥ v = signedRowCoeff m Z := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have hc : signedRowCoeff m (acRootSeries (fun j => (roots j)⁻¹) Z) =
      fun j => ((1 - F)^2 *ᵥ v) 0 + (roots j)⁻¹ * ((1 - F)^2 *ᵥ v) 1 := by
    funext j
    rw [acRootSeriesCoeff, hv]
  rw [hc]
  funext u
  exact rootPR_frob p a A B roots hp hd h hne v u

theorem acRootSeries_zero_iff (ρ : Fin 2 → L) (hne : ρ 0 ≠ ρ 1)
    (Z : Fin 2 → PowerSeries L) (m : ℕ) :
    signedRowCoeff m (acRootSeries ρ Z) = 0 ↔ signedRowCoeff m Z = 0 := by
  constructor
  · intro hz
    have h (j : Fin 2) : signedRowCoeff m Z 0 + ρ j * signedRowCoeff m Z 1 = 0 :=
      (acRootSeriesCoeff ρ Z m j).symm.trans (congrFun hz j)
    have h1 : signedRowCoeff m Z 1 = 0 :=
      (mul_eq_zero.mp (show (ρ 0 - ρ 1) * signedRowCoeff m Z 1 = 0 by
        linear_combination h 0 - h 1)).resolve_left (sub_ne_zero.mpr hne)
    have h0 : signedRowCoeff m Z 0 = 0 := by simpa [h1] using h 0
    funext j
    fin_cases j
    · exact h0
    · exact h1
  · intro hz
    funext j
    rw [acRootSeriesCoeff, hz]
    simp

#print axioms correctedPR_eq
end Q484.Signed
