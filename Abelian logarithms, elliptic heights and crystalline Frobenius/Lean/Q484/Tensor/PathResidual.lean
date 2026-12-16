import Q484.Tensor.AllResidual
import Q484.Tensor.LocalPath

namespace Q484.Tensor
open NumberField MvPolynomial

theorem path_grid_residual {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d n : ℕ) (L : ∀ v, List (Matrix I I (MvPolynomial V (K v))))
    (D : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hn : ∀ v, (L v).length = n)
    (hL : ∀ v, ∀ P ∈ L v, ∀ i j, (P i j).totalDegree ≤ d)
    (hD : ∀ v i j, (D v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * ((n + 1) * d) + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (W : ∀ v, List (Matrix I I (K v))) (E : ∀ v, Matrix I J (K v))
    (B δ : ↥s → ℝ) (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v)
    (hw : ∀ v, List.Forall₂ (fun (Y : Matrix I I (K v))
      (P : Matrix I I (MvPolynomial V (K v))) =>
      ∀ i j, localPair (B v) (δ v) (Y i j) (eval (x v) (P i j))) (W v) (L v))
    (he : ∀ v i j, localPair (B v) (δ v) (E v i j) (eval (x v) (D v i j)))
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * ((n + 1) * d) + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor ((W v).prod * E v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor (((L v).prod * D v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ n * (B v ^ (n+1)) ^ t) ≤
      ‖σ v ((2 : F) ^ q)‖) :
    ∃ c : Ideal (RingOfIntegers F) → (V → Fin (t * ((n+1) * d) + 1)) → F,
      ∀ m ∈ s, m.IsMaximal → ∀ ij, Q484.Spectral.localMultiple (2 ^ q) (R m : Set F)
        (ξ * (A ij - ∑ a, c m a * T m a ij)) := by
  have hpair := fun v => localPathBounds (ultra v) (L v) (D v) (W v) (E v)
    (x v) (zero_le_one.trans (hB v)) (hd v).le (hw v) (he v)
  simp only [hn] at hpair
  refine all_grid_residual s R K σ hσ ultra hr t ((n+1)*d)
    (fun v => (L v).prod * D v) ?_ x nodes hnodes (fun v => (W v).prod * E v)
    (fun v => B v ^ (n+1)) (fun v => δ v * B v ^ n)
    (fun v => one_le_pow₀ (hB v))
    (fun v => mul_pos (hd v) (pow_pos (zero_lt_one.trans_le (hB v)) n))
    (fun v i j => (hpair v i j).1) (fun v i j => (hpair v i j).2.1)
    (fun v i j => (hpair v i j).2.2) A T hA hT q ξ bound hm hsize hscale
  intro v i j
  simpa only [hn] using polynomialPathDegree (L v) (D v) d (hL v) (hD v) i j

end Q484.Tensor
