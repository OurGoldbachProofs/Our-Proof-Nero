import Mathlib

namespace Q484.Height
open MvPolynomial
set_option maxHeartbeats 800000

variable {K A ι κ : Type*} [Field K] [CommRing A] [Algebra K A]

theorem independentSubstitution (u v : ι → A)
    (f g : ι → MvPolynomial ι K)
    (h : AlgebraicIndependent K u)
    (hf : ∀ i, aeval u (f i) = v i)
    (hg : ∀ i, aeval g (f i) = X i) :
    AlgebraicIndependent K v := by
  have e : (aeval u).comp (aeval f) = (aeval v : MvPolynomial ι K →ₐ[K] A) := by
    ext i
    simp [hf]
  have d : (aeval g).comp (aeval f) = AlgHom.id K (MvPolynomial ι K) := by
    ext1 i
    simp only [AlgHom.comp_apply, aeval_X, hg, AlgHom.id_apply]
  change Function.Injective (aeval v : MvPolynomial ι K →ₐ[K] A)
  rw [← e]
  intro a b hab
  simp only [AlgHom.comp_apply] at hab
  have eq : aeval f a = aeval f b := h hab
  have eq' := congrArg (aeval g) eq
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, d] at eq'
  exact eq'

-- Lines 2354–2366. The first block may include both logarithms and primitives.
theorem jointTranslate (x : ι → A) (y : κ → A) (p : κ → MvPolynomial ι K)
    (h : AlgebraicIndependent K (Sum.elim x y)) :
    AlgebraicIndependent K (Sum.elim x (fun j => y j - aeval x (p j))) := by
  let z : ι → MvPolynomial (ι ⊕ κ) K := fun i => X (Sum.inl i)
  let g : ι ⊕ κ → MvPolynomial (ι ⊕ κ) K :=
    Sum.elim z (fun j => X (Sum.inr j) + aeval z (p j))
  have e : (aeval (Sum.elim x y)).comp (aeval z) =
      (aeval x : MvPolynomial ι K →ₐ[K] A) := by
    ext i
    simp [z]
  have d : (aeval g).comp (aeval z) =
      (aeval z : MvPolynomial ι K →ₐ[K] MvPolynomial (ι ⊕ κ) K) := by
    ext i
    simp [g, z]
  refine independentSubstitution _ _
    (Sum.elim z (fun j => X (Sum.inr j) - aeval z (p j))) g h ?_ ?_
  · rintro (i | j)
    · simp [z]
    · have he : aeval (Sum.elim x y) (aeval z (p j)) = aeval x (p j) :=
        DFunLike.congr_fun e (p j)
      simp only [Sum.elim_inr, map_sub, aeval_X, he]
  · rintro (i | j)
    · simp [z, g]
    · have hd : aeval g (aeval z (p j)) = aeval z (p j) :=
        DFunLike.congr_fun d (p j)
      simp only [Sum.elim_inr, map_sub, aeval_X, hd]
      simp [g]

theorem jointScale (x : ι → A) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (h : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => algebraMap K A (c i) * x i) := by
  refine independentSubstitution _ _ (fun i => C (c i) * X i)
    (fun i => C ((c i)⁻¹) * X i) h ?_ ?_
  · intro i
    simp
  · intro i
    simp only [map_mul, aeval_C, aeval_X]
    change C (c i) * (C ((c i)⁻¹) * X i) = X i
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hc i), map_one, one_mul]

theorem bool_square {a b : A}
    (h : AlgebraicIndependent K (fun t : Bool => if t then b else a)) :
    AlgebraicIndependent K (fun t : Bool => if t then b ^ 2 else a) := by
  let f : Bool → MvPolynomial Bool K := fun t => if t then X t ^ 2 else X t
  let g : Bool → MvPolynomial Bool K := fun t => if t then X t else X t ^ 2
  have e : (aeval g).comp (aeval f) = MvPolynomial.expand (σ := Bool) (R := K) 2 := by
    ext1 t
    cases t <;> simp [f, g]
  have hf : AlgebraicIndependent K f := by
    intro p q hpq
    apply MvPolynomial.expand_injective (n := 2) (by decide)
    rw [← e]
    simp only [AlgHom.comp_apply]
    exact congrArg (aeval g) hpq
  have eq : (fun t => aeval (fun s : Bool => if s then b else a) (f t)) =
      (fun t : Bool => if t then b ^ 2 else a) := by
    funext t
    cases t <;> simp [f]
  rw [← eq]
  exact h.aeval_of_algebraicIndependent hf

end Q484.Height
