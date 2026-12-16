import Mathlib

namespace Q484.Projection
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]

def amitsurEval (f g : S →ₐ[R] T) : S ⊗[R] S →ₐ[R] T :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

@[simp] theorem amitsurEval_tmul (f g : S →ₐ[R] T) (x y : S) :
    amitsurEval f g (x ⊗ₜ[R] y) = f x * g y := by
  simp [amitsurEval]

def amitsurBoundary : S →ₗ[R] S ⊗[R] S :=
  (includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap -
    (includeLeft : S →ₐ[R] S ⊗[R] S).toLinearMap

theorem amitsurBoundary_apply (s : S) :
    amitsurBoundary (R := R) s = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 := rfl

theorem amitsur_one [Module.FaithfullyFlat R S] (c : S ⊗[R] S)
    (h : ∀ (T : Type) [CommRing T] [Algebra R T] (f g k : S →ₐ[R] T),
      amitsurEval f g c + amitsurEval g k c = amitsurEval f k c) :
    ∃ s : S, c = 1 ⊗ₜ[R] s - s ⊗ₜ[R] 1 := by
  let f : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeLeft
  let g : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight.comp includeLeft
  let k : S →ₐ[R] S ⊗[R] (S ⊗[R] S) := includeRight.comp includeRight
  let d : S →ₗ[R] S ⊗[R] S := amitsurBoundary
  have h₁ (z : S ⊗[R] S) : amitsurEval g k z = (1 : S) ⊗ₜ[R] z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, TensorProduct.tmul_add]
    | tmul x y =>
      simp only [amitsurEval_tmul, g, k, AlgHom.comp_apply, includeLeft_apply,
        includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  have h₂ (z : S ⊗[R] S) :
      amitsurEval f k z - amitsurEval f g z = d.lTensor S z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; abel
    | tmul x y =>
      simp only [amitsurEval_tmul, f, g, k, AlgHom.comp_apply, includeLeft_apply,
        includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
        LinearMap.lTensor_tmul, d, amitsurBoundary_apply, TensorProduct.tmul_sub]
  have hc : (1 : S) ⊗ₜ[R] c = d.lTensor S c := by
    rw [← h₁, ← h₂, ← h _ f g k]
    abel
  let q := (LinearMap.range d).mkQ
  have hz : (1 : S) ⊗ₜ[R] q c = 0 := by
    rw [← LinearMap.lTensor_tmul, hc, ← LinearMap.comp_apply,
      ← LinearMap.lTensor_comp]
    have hq : q.comp d = 0 := by
      ext s
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨s, rfl⟩
    rw [hq, LinearMap.lTensor_zero, LinearMap.zero_apply]
  have hq : q c = 0 := by simpa using hz
  obtain ⟨s, hs⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mp hq
  exact ⟨s, hs.symm⟩

end
end Q484.Projection
