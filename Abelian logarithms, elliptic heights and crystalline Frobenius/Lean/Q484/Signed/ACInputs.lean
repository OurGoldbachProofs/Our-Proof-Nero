import Q484.Signed.ACLeading
import Q484.Signed.RootConstant

namespace Q484.Signed
open PowerSeries
open scoped Matrix

set_option maxHeartbeats 900000 in
theorem signed_ac_inputs {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] (q : ι → L) (H : Sym2 ι → L)
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L)) (Y : Fin 2 → PowerSeries L)
    (n : ℕ) (P b α β t : K) (s x y : L) (r : Fin 2 → L)
    (hp : P ≠ 0) (hu : P - (b - 1)^2 ≠ 0) (hw : 2 - b ≠ 0)
    (hd : P + 1 - b ≠ 0) (hβ : β ≠ 0)
    (he : ∀ i, algebraMap K L b * r i - algebraMap K L P * r i ^ 2 = 1) (hne : r 0 ≠ r 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L b)] *
        (!![algebraMap K L b, algebraMap K L P; -1, 0])⁻¹) *ᵥ ![1, -r j])
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c)
    (lead : ∀ j, coeff n (Y j) = s * ((1 - r j) ^ 2 * (x + r j * y))) :
    (A.map constantCoeff).det ≠ 0 ∧
    (P - (b - 1)^2) * ((1-P)/P) - (2-b) * (2-b) ≠ 0 ∧
    ∃ a : Fin 2 → L,
      a 0 = s * (algebraMap K L (P - (b - 1)^2) *
        signedRegulator q H t (signedSlope α β (P - (b - 1)^2) (2-b))) ∧
      a 1 = s * (algebraMap K L (2-b) *
        signedRegulator q H t (signedSlope α β (2-b) ((1-P)/P))) ∧
      signedRowCoeff n Y = a ᵥ* A.map constantCoeff := by
  have hp' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hp
  refine ⟨signed_sprung_det A _ _ r hp' he hne hA, ?_, ?_⟩
  · have h := signedMatrix_det P b hp
    simp only [signedMatrix, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h
    rw [h]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hd)) hp
  · refine ⟨![s * (algebraMap K L (P - (b - 1)^2) * x + algebraMap K L (2-b) * y),
        s * (algebraMap K L (2-b) * x + algebraMap K L ((1-P)/P) * y)],
        signed_paired_row q H t α β _ _ s x y hu hβ pair,
        signed_paired_row q H t α β _ _ s x y hw hβ pair, ?_⟩
    have hc (j : Fin 2) := (hA j).trans (signed_root_column _ _ (r j) hp' (he j))
    have hr (j : Fin 2) : algebraMap K L P * r j ^ 2 - algebraMap K L b * r j + 1 = 0 := by
      linear_combination -(he j)
    simpa only [map_sub, map_pow, map_one, map_ofNat, map_div₀] using
      signed_ac_leading A Y n _ _ s x y r hp' hr (fun j => congrFun (hc j) 0)
        (fun j => congrFun (hc j) 1) lead

end Q484.Signed
