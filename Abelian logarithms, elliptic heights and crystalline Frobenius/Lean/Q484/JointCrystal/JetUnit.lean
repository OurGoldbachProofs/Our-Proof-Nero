import Q484.JointCrystal.JetSample

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Criterion
noncomputable section

variable {ι κ K : Type} [Field K] [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

theorem jetMatrix_unit (B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (c : Cross ι κ K) (hB : B.det ≠ 0) : IsUnit (jetMatrix B m c).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB))
  intro x y h
  rw [jetMatrix, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  have hs : x .scalar = y .scalar := congrFun h .scalar
  have hl (i : ι) (a : Fin 2) : x (.log i a) = y (.log i a) := by
    have e : B *ᵥ (fun b => x (.log i b) + x .scalar * m (.inl (i,b))) =
        B *ᵥ (fun b => y (.log i b) + y .scalar * m (.inl (i,b))) :=
      funext fun b => congrFun h (.log i b)
    rw [hs] at e
    exact add_right_cancel (congrFun (inj e) a)
  have he : logPart x = logPart y := funext fun p => hl p.1 p.2
  funext s
  cases s with
  | scalar => exact hs
  | log i a => exact hl i a
  | center j =>
    have e : x (.center j) + c (logPart x) j + x .scalar * m (.inr j) =
        y (.center j) + c (logPart y) j + y .scalar * m (.inr j) := congrFun h (.center j)
    rw [he,hs] at e
    exact add_right_cancel (add_right_cancel e)
  | moving a b =>
    have e : B *ᵥ (fun i => x (.moving i b)) = B *ᵥ (fun i => y (.moving i b)) :=
      funext fun i => congrFun h (.moving i b)
    exact congrFun (inj e) a
  | fixed a b => exact congrFun h (.fixed a b)

theorem periodMatrix_unit (U : Matrix (Fin 2) (Fin 2) K) (hU : U.det ≠ 0) :
    IsUnit (periodMatrix (ι := ι) (κ := κ) U).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det U).mpr (isUnit_iff_ne_zero.mpr hU))
  intro x y h
  rw [periodMatrix, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at h
  funext s
  cases s with
  | scalar => exact mul_left_cancel₀ hU (congrFun h .scalar)
  | log i a =>
    have e : U *ᵥ (fun b => x (.log i b)) = U *ᵥ (fun b => y (.log i b)) :=
      funext fun b => congrFun h (.log i b)
    exact congrFun (inj e) a
  | center j => exact congrFun h (.center j)
  | moving a b =>
    have e : U *ᵥ (fun i => x (.moving i b)) = U *ᵥ (fun i => y (.moving i b)) :=
      funext fun i => congrFun h (.moving i b)
    exact congrFun (inj e) a
  | fixed a b =>
    have e : U *ᵥ (fun i => x (.fixed i b)) = U *ᵥ (fun i => y (.fixed i b)) :=
      funext fun i => congrFun h (.fixed i b)
    exact congrFun (inj e) a

end
end Q484.JointCrystal
