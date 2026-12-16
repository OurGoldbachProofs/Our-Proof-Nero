import Mathlib

namespace Q484.AddGraph
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section

abbrev Triple (K : Type) [Field K] (B : Fin 3 → Type) [∀ i, CommRing (B i)]
    [∀ i, Algebra K (B i)] := (B 0 ⊗[K] B 1) ⊗[K] B 2

variable {K : Type} [Field K] (B : Fin 3 → Type) [∀ i, CommRing (B i)]
  [∀ i, Algebra K (B i)]

/-- Coordinate maps from the three affine factors. -/
def incl (r : Fin 3) : B r →ₐ[K] Triple K B := by
  refine Fin.cases ?_ (fun s => ?_) r
  · exact (includeLeft : (B 0 ⊗[K] B 1) →ₐ[K] Triple K B).comp includeLeft
  · refine Fin.cases ?_ (fun t => ?_) s
    · exact (includeLeft : (B 0 ⊗[K] B 1) →ₐ[K] Triple K B).comp includeRight
    · refine Fin.cases ?_ (fun u => Fin.elim0 u) t
      exact (includeRight : B 2 →ₐ[K] Triple K B)

@[simp] theorem incl_zero (b : B 0) :
    incl (K := K) B 0 b = (b ⊗ₜ[K] (1 : B 1)) ⊗ₜ[K] (1 : B 2) := rfl

@[simp] theorem incl_one (b : B 1) :
    incl (K := K) B 1 b = ((1 : B 0) ⊗ₜ[K] b) ⊗ₜ[K] (1 : B 2) := rfl

@[simp] theorem incl_two (b : B 2) :
    incl (K := K) B 2 b = (1 : B 0 ⊗[K] B 1) ⊗ₜ[K] b := rfl

variable {I : Type} (x : ∀ i, I → B i)

def X (u : Fin 3 × I) : Triple K B := incl (K := K) B u.1 (x u.1 u.2)

theorem aeval_X_rename (r : Fin 3) (p : MvPolynomial I K) :
    MvPolynomial.aeval (X (K := K) B x) (MvPolynomial.rename (Prod.mk r) p) =
      incl (K := K) B r (MvPolynomial.aeval (x r) p) := by
  have he : MvPolynomial.aeval (R := K) (X (K := K) B x ∘ Prod.mk r) =
      (incl (K := K) B r).comp (MvPolynomial.aeval (x r)) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [MvPolynomial.aeval_X, AlgHom.comp_apply, MvPolynomial.aeval_X]
    rfl
  rw [MvPolynomial.aeval_rename, he]
  rfl

theorem aeval_X_surjective
    (hx : ∀ i, Function.Surjective (MvPolynomial.aeval (R := K) (x i))) :
    Function.Surjective (MvPolynomial.aeval (R := K) (X (K := K) B x)) := by
  let S := (MvPolynomial.aeval (R := K) (X (K := K) B x)).range
  have hi (i : Fin 3) (b : B i) : incl (K := K) B i b ∈ S := by
    obtain ⟨p, rfl⟩ := hx i b
    exact ⟨MvPolynomial.rename (Prod.mk i) p, aeval_X_rename B x i p⟩
  intro z
  change z ∈ S
  induction z using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add a b ha hb => exact S.add_mem ha hb
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul]; exact S.zero_mem
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact S.add_mem ha hb
    | tmul a b =>
      have h := S.mul_mem (S.mul_mem (hi 0 a) (hi 1 b)) (hi 2 c)
      simpa only [incl_zero, incl_one, incl_two, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, mul_one] using h

end
end Q484.AddGraph
