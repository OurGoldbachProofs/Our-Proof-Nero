import Q484.AddBounds.Cross

namespace Q484.AddBounds
open MvPolynomial

variable {K I A : Type} [Field K] [Fintype I] [Fintype A]

theorem three_charts {R : A → Type} [∀ a, CommRing (R a)] [∀ a, Algebra K (R a)]
    (X : ∀ a, Fin 3 × I → R a)
    (hX : ∀ a, Function.Surjective (aeval (R := K) (X a)))
    (y : A → I → K)
    (hf : ∀ a i j, X a (0,i) * X a (2,j) - X a (0,j) * X a (2,i) ∈
      Ideal.span (Set.range (fun k => X a (1,k) - algebraMap K (R a) (y a k))))
    (v : K → ℝ) (hv : ∀ a, 0 ≤ v a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (L : Type) [NormedField L] [Algebra K L],
      (∀ a : K, ‖algebraMap K L a‖ = v a) →
      ∀ (a : A) (e : R a →ₐ[K] L), (∀ t, ‖e (X a t)‖ ≤ 1) →
      ∀ (δ : ℝ), 0 ≤ δ → (∀ k, ‖e (X a (1,k)) - algebraMap K L (y a k)‖ ≤ δ) →
      ∀ i j, ‖e (X a (0,i)) * e (X a (2,j)) - e (X a (0,j)) * e (X a (2,i))‖ ≤ C * δ := by
  classical
  choose P hP using fun a i j => cross_expansion (X a) (hX a) (y a) i j (hf a i j)
  obtain ⟨C,hC,h⟩ := weighted_bound (fun u : A × I × I => P u.1 u.2.1 u.2.2) v hv
  refine ⟨C,hC,?_⟩
  intro L inst alg he a e hx δ hd hdif i j
  rw [hP a i j L e]
  exact h L he (a,i,j) (fun t => e (X a t)) hx _ δ hd hdif

end Q484.AddBounds
