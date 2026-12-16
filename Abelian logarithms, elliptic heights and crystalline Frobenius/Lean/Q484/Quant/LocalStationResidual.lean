import Q484.Quant.SmallResidual
import Q484.Tensor.PathValues

namespace Q484.Quant
open NumberField MvPolynomial Q484.Tensor Q484.Criterion Q484.Spectral
open scoped NumberField Classical

/-- The endpoint already contains the product of all stations. No further
factors precede it. Evaluate the same matrix over F before all embeddings. -/
theorem station_endpoint_residual {F I J V : Type} [Field F] [NumberField F]
    [Fintype I] [DecidableEq I] [Fintype J] [Fintype V] [DecidableEq V]
    (s : Finset (Ideal (𝓞 F))) (R : Ideal (𝓞 F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →+* K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ a : F, ‖σ v a‖ ≤ 1 → a ∈ R v.val)
    (t d : ℕ) (endpoint : Matrix I J F)
    (term : Ideal (𝓞 F) → Matrix I J (MvPolynomial V F))
    (x : ∀ v, V → K v)
    (grid : Ideal (𝓞 F) → V → Fin (t * ((0+1)*d) + 1) → F)
    (hinj : ∀ v : ↥s, ∀ a, Function.Injective (fun i => σ v (grid v.val a i)))
    {B P : ℝ} (hb : 1 ≤ B)
    (deg : ∀ v i j, (MvPolynomial.map (σ v) (term v.val i j)).totalDegree ≤ d)
    (hend : ∀ v i j, localPair B ((2 : ℝ)^(-30*P) * B) (σ v (endpoint i j))
      (eval (x v) (MvPolynomial.map (σ v) (term v.val i j))))
    (q : ℕ) (ξ : F) (cost : ↥s → ℝ)
    (hcost : ∀ v, ‖σ v ξ‖ * (B * B ^ t) ≤ (2 : ℝ) ^ cost v)
    (hq : ∀ v, cost v + q ≤ 30 * P)
    (hnorm : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖σ v ((2 : F) ^ q)‖) :
    let A := fun ij : (Fin t → I) × (Fin t → J) => pathTensor endpoint ij.1 ij.2
    let T := fun v (a : V → Fin (t*((0+1)*d)+1)) (ij : (Fin t → I) × (Fin t → J)) =>
      pathTensor ((term v).map (eval (fun u => grid v u (a u)))) ij.1 ij.2
    ∃ c : Ideal (𝓞 F) → (V → Fin (t*((0+1)*d)+1)) → F,
      ∀ m ∈ s, m.IsMaximal → ∀ ij, localMultiple (2 ^ q) (R m : Set F)
        (ξ * (A ij - ∑ a, c m a * T m a ij)) := by
  intro A T
  let bound := fun v : ↥s => 1 + ∑ a, ∑ ij, ‖σ v (T v.val a ij)‖
  have hbound : ∀ v a ij, ‖σ v (T v.val a ij)‖ ≤ bound v := by
    intro v a ij
    calc
      _ ≤ ∑ k, ‖σ v (T v.val a k)‖ :=
        Finset.single_le_sum (f := fun k => ‖σ v (T v.val a k)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ ij)
      _ ≤ ∑ b, ∑ k, ‖σ v (T v.val b k)‖ :=
        Finset.single_le_sum (f := fun b => ∑ k, ‖σ v (T v.val b k)‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a)
      _ ≤ _ := le_add_of_nonneg_left zero_le_one
  refine small_path_residual s R K σ hσ ultra hr t d 0 (fun _ => [])
    (fun v => (term v.val).map (MvPolynomial.map (σ v))) (fun _ => rfl)
    (fun _ _ h => by simp at h) deg x (fun v u r => σ v (grid v.val u r)) hinj
    (fun _ => []) (fun v => endpoint.map (σ v)) (fun _ => B) P (fun _ => hb)
    (fun _ => .nil) hend A T ?_ ?_ q ξ bound (fun _ => by unfold bound; positivity)
    hbound cost (by simpa only [Nat.zero_add, pow_one] using hcost) hq hnorm
  · intro v ij
    simpa only [A, List.map_nil, List.prod_nil, Matrix.one_mul] using
      pathValuesA (σ v) [] endpoint ij
  · intro v a ij
    simpa only [T, List.map_nil, List.prod_nil, Matrix.one_mul] using
      pathValuesT (σ v) [] (term v.val) (grid v.val) a ij

end Q484.Quant
