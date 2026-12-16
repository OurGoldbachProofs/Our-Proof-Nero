import Q484.Tensor.Residual
import Q484.Criterion.LocalData

namespace Q484.Tensor
open NumberField MvPolynomial

-- Each chosen place has its own completion, evaluation and node tables.
-- Approximation of weights is simultaneous over the array coordinates.
theorem all_grid_residual {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d : ℕ) (p : ∀ v, Matrix I J (MvPolynomial V (K v)))
    (hp : ∀ v i j, (p v i j).totalDegree ≤ d)
    (x : ∀ v, V → K v) (nodes : ∀ v, V → Fin (t * d + 1) → K v)
    (hnodes : ∀ v a, Function.Injective (nodes v a))
    (M : ∀ v, Matrix I J (K v)) (B δ : ↥s → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v)
    (hf : ∀ v i j, ‖M v i j‖ ≤ B v)
    (hg : ∀ v i j, ‖eval (x v) (p v i j)‖ ≤ B v)
    (he : ∀ v i j, ‖M v i j - eval (x v) (p v i j)‖ ≤ δ v)
    (A : (Fin t → I) × (Fin t → J) → F)
    (T : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) →
      (Fin t → I) × (Fin t → J) → F)
    (hA : ∀ v ij, σ v (A ij) = pathTensor (M v) ij.1 ij.2)
    (hT : ∀ v a ij, σ v (T v.val a ij) =
      pathTensor ((p v).map (eval (fun u => nodes v u (a u)))) ij.1 ij.2)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖) :
    ∃ c : Ideal (RingOfIntegers F) → (V → Fin (t * d + 1)) → F,
      ∀ m ∈ s, m.IsMaximal → ∀ ij, Q484.Spectral.localMultiple (2 ^ q) (R m : Set F)
        (ξ * (A ij - ∑ a, c m a * T m a ij)) := by
  classical
  have localResult := fun v : ↥s =>
    powered_grid_residual (σ v) (hσ v) (ultra v) (R v.val) (hr v)
      t d (p v) (hp v) (x v) (nodes v) (hnodes v) (M v) (hB v) (hd v)
      (hf v) (hg v) (he v) A (T v.val) (hA v) (hT v) q ξ (bound v) (hm v)
      (hsize v) (hscale v)
  choose c hc using localResult
  refine ⟨fun m => if h : m ∈ s then c ⟨m,h⟩ else 0, ?_⟩
  intro m hm' _ ij
  simp only [dif_pos hm']
  exact hc ⟨m,hm'⟩ ij

end Q484.Tensor
