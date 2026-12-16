import Q484.Readout.TensorShear

namespace Q484.Height
open Q484.Readout

variable {ι : Type} [Fintype ι] (k : ℕ) (B : Matrix ι ι ℤ)
  (A : Matrix (Fin k → ι) (Fin k → ι) ℤ) (M : Matrix ι ι ℂ) (n : ℤ)
  (hB : B.map (Int.castRingHom ℂ) = (n : ℂ) • M)
  (hA : ∀ x, (A.map (Int.castRingHom ℂ)).mulVec x = (n : ℂ)^k • tensorAction k M x)

include hB hA in
theorem tensor_entries (i j : Fin k → ι) :
    A i j = ∏ t, B (i t) (j t) := by
  classical
  have he (a b : ι) : (Int.castRingHom ℂ) (B a b) = (n : ℂ) * M a b :=
    congrArg (fun D : Matrix ι ι ℂ => D a b) hB
  have ht (x : (Fin k → ι) → ℂ) : tensorAction k M x =
      (Matrix.of fun a b : Fin k → ι => ∏ t, M (a t) (b t)).mulVec x := rfl
  have hc := hA (Pi.single j 1)
  rw [ht, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hc
  apply Int.cast_injective (α := ℂ)
  change (Int.castRingHom ℂ) (A i j) = (Int.castRingHom ℂ) (∏ t, B (i t) (j t))
  rw [map_prod]
  simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  exact congrFun hc i

include hB hA in
theorem tensor_compare {K : Type*} [Field K] (P : Matrix ι ι K)
    (hP : B.map (Int.castRingHom K) = (n : K) • P) (x : (Fin k → ι) → K) :
    (A.map (Int.castRingHom K)).mulVec x =
      (n : K)^k • (Matrix.of fun i j : Fin k → ι => ∏ t, P (i t) (j t)).mulVec x := by
  have he (a b : ι) : (Int.castRingHom K) (B a b) = (n : K) * P a b :=
    congrArg (fun D : Matrix ι ι K => D a b) hP
  funext i
  change (∑ j : Fin k → ι, (Int.castRingHom K) (A i j) * x j) =
    (n : K)^k * ∑ j : Fin k → ι, (∏ t, P (i t) (j t)) * x j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensor_entries k B A M n hB hA i j]
  simp only [map_prod, he, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

end Q484.Height
