import Q484.Crystal.CMEmbeddings
import Q484.Crystal.PadicSplit
import Q484.Crystal.SplitClasses
import Q484.Crystal.LocalQuadraticSplit

namespace Q484.Crystal

open scoped TensorProduct
open Module

private theorem split_of_rank_two {K F : Type*} [Field K] [Field F]
    [Algebra ℚ K] [Algebra ℚ F] (hdim : finrank ℚ K = 2)
    (σ τ : K →ₐ[ℚ] F) (hne : σ ≠ τ) :
    Nonempty ((F ⊗[ℚ] K) ≃ₐ[F] F × F) := by
  let : FiniteDimensional ℚ K :=
    FiniteDimensional.of_finrank_pos (by omega : 0 < finrank ℚ K)
  exact ⟨local_quadratic_split hdim σ τ hne⟩

/-- An infinite sequence of pairwise nonisomorphic imaginary quadratic
fields split at the given prime, including the prime two. -/
theorem split_imaginary_quadratics (p : ℕ) [hp : Fact p.Prime] :
    ∃ D : ℕ → {d : ℤ // d < 0},
      (∀ n, finrank ℚ (quadraticField (D n)) = 2) ∧
      (Pairwise fun m n => IsEmpty (quadraticField (D m) ≃ₐ[ℚ] quadraticField (D n))) ∧
      (∀ n, Nonempty ((ℚ_[p] ⊗[ℚ] quadraticField (D n)) ≃ₐ[ℚ_[p]] ℚ_[p] × ℚ_[p])) := by
  obtain ⟨d,hd,hs⟩ := split_class_sequence p hp.out
  let D : ℕ → {d : ℤ // d < 0} := fun n => ⟨d n,(hd n).1⟩
  refine ⟨D, fun n => quadraticField_degree (D n),
    quadraticFamily_distinct d (fun n => (hd n).1) hs, ?_⟩
  intro n
  obtain ⟨z,hz⟩ := padic_sqrt_of_modEq p (d n) (hd n).2
  obtain ⟨σ,τ,hne⟩ := quadratic_embeddings (D n) z hz
  exact split_of_rank_two (quadraticField_degree (D n)) σ τ hne

end Q484.Crystal
