import Q484.AddBounds.Ideal
import Q484.AddBounds.Eval

namespace Q484.AddBounds

open MvPolynomial
variable {K I A : Type} [Field K] [Fintype I] [Fintype A]

theorem eval_aeval {R L ι : Type} [CommRing R] [CommRing L] [Algebra K R] [Algebra K L]
    (e : R →ₐ[K] L) (X : ι → R) (p : MvPolynomial ι K) :
    e (aeval X p) = aeval (fun i => e (X i)) p := by
  have h : e.comp (aeval X) = aeval (fun i => e (X i)) := by
    ext i
    simp
  exact DFunLike.congr_fun h p

theorem cross_expansion {R : Type} [CommRing R] [Algebra K R]
    (X : Fin 3 × I → R) (hX : Function.Surjective (aeval (R := K) X))
    (y : I → K) (i j : I)
    (hf : X (0,i) * X (2,j) - X (0,j) * X (2,i) ∈
      Ideal.span (Set.range (fun k => X (1,k) - algebraMap K R (y k)))) :
    ∃ P : I → MvPolynomial (Fin 3 × I) K, ∀ (L : Type) [Field L] [Algebra K L]
      (e : R →ₐ[K] L),
      e (X (0,i)) * e (X (2,j)) - e (X (0,j)) * e (X (2,i)) =
      ∑ k, aeval (fun t => e (X t)) (P k) * (e (X (1,k)) - algebraMap K L (y k)) := by
  obtain ⟨P,hP⟩ := ideal_polynomial_representation X hX _ _ hf
  refine ⟨P,?_⟩
  intro L inst alg e
  simpa only [map_sub, map_mul, map_sum, AlgHom.commutes, eval_aeval] using congrArg e hP

theorem weighted_bound {ι : Type} (P : A → I → MvPolynomial ι K)
    (v : K → ℝ) (hv : ∀ a, 0 ≤ v a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [NormedField L] [Algebra K L],
      (∀ a : K, ‖algebraMap K L a‖ = v a) →
      ∀ (a : A) (x : ι → L), (∀ i, ‖x i‖ ≤ 1) →
      ∀ (d : I → L) (r : ℝ), 0 ≤ r → (∀ k, ‖d k‖ ≤ r) →
      ‖∑ k, aeval x (P a k) * d k‖ ≤ C * r := by
  classical
  let b := fun a k => ∑ m ∈ (P a k).support, v ((P a k).coeff m)
  have hb (a k) : 0 ≤ b a k := Finset.sum_nonneg fun _ _ => hv _
  have ht (a) : 0 ≤ ∑ k, b a k := Finset.sum_nonneg fun k _ => hb a k
  refine ⟨1 + ∑ a, ∑ k, b a k, le_add_of_nonneg_right
    (Finset.sum_nonneg fun a _ => ht a), ?_⟩
  intro L inst alg he a x hx d r hr hd
  have ha : ∑ k, b a k ≤ 1 + ∑ u, ∑ k, b u k :=
    (Finset.single_le_sum (f := fun u => ∑ k, b u k) (fun u _ => ht u)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_left zero_le_one)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ha hr))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul (by simpa only [b,he] using aeval_norm_le (P a k) x hx)
    (hd k) (norm_nonneg _) (hb a k)

end Q484.AddBounds
