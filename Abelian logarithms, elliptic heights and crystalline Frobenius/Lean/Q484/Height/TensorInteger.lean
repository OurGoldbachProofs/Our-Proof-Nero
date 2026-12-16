import Q484.Readout.TensorShear

namespace Q484.Height

open Q484.Readout

/-- Clearing a denominator before taking the tensor power clears its kth
power in the action on all tensors. -/
theorem tensor_integer {ι : Type} [Fintype ι]
    (k : ℕ) (A : Matrix ι ι ℤ) (M : Matrix ι ι ℂ) (n : ℤ)
    (h : A.map (Int.castRingHom ℂ) = (n : ℂ) • M) :
    ∃ B : Matrix (Fin k → ι) (Fin k → ι) ℤ, ∀ x,
      (B.map (Int.castRingHom ℂ)).mulVec x = (n : ℂ)^k • tensorAction k M x := by
  have he (i j : ι) : (Int.castRingHom ℂ) (A i j) = (n : ℂ) * M i j :=
    congrArg (fun D : Matrix ι ι ℂ => D i j) h
  refine ⟨Matrix.of (fun i j : Fin k → ι => ∏ t, A (i t) (j t)), ?_⟩
  intro x
  funext i
  change (∑ j : Fin k → ι, (Int.castRingHom ℂ) (∏ t, A (i t) (j t)) * x j) =
    (n : ℂ)^k * ∑ j : Fin k → ι, (∏ t, M (i t) (j t)) * x j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_prod, he, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

end Q484.Height
