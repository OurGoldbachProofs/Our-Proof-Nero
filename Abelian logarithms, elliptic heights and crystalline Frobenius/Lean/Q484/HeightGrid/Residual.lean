import Q484.HeightGrid.Contract
import Q484.Tensor.AllResidual

namespace Q484.HeightGrid
open NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

def markedPaths (t d : ℕ) (P : X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (u : MarkParam I J → Fin (t*d+1)) (ij : (Fin t → X) × (Fin t → Y)) : F :=
  ∏ k, eval (fun i => gridNode F (u i)) (contract row col r f a (P (ij.1 k) (ij.2 k)))

set_option maxHeartbeats 1800000 in
theorem marked_residual
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →ₐ[ℚ] K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ b : F, ‖σ v b‖ ≤ 1 → b ∈ R v.val)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (hp : ∀ v : ↥s, ∀ i j, (MvPolynomial.map (σ v).toRingHom
      (contract row col r f a (P v.val i j))).totalDegree ≤ d)
    (z : ∀ v, MarkParam I J → K v) (hz : ∀ v, aeval (projectMarks (z v)) f = 0)
    (A : Matrix X Y F) (B δ : ↥s → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hf : ∀ v i j, ‖σ v (A i j)‖ ≤ B v)
    (original : ∀ v, X → Y → Word I J r → K v)
    (hA : ∀ v i j, σ v (A i j) = ∑ w, original v i j w *
      pureCoordinates (2*r) (direction I J (K v)) w)
    (he : ∀ v i j w, ‖original v i j w -
      eval (z v) (MvPolynomial.map (σ v).toRingHom (P v.val i j w))‖ ≤ δ v)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ (v : ↥s) u ij,
      ‖σ v (markedPaths row col r f a t d (P v.val) u ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖) :
    ∃ c : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
      ∀ m ∈ s, m.IsMaximal → ∀ ij : (Fin t → X) × (Fin t → Y),
        localMultiple (2 ^ q) (R m : Set F)
          (ξ * (pathTensor A ij.1 ij.2 - ∑ u, c m u * markedPaths row col r f a t d (P m) u ij)) := by
  let p := fun v : ↥s => Matrix.of fun i j =>
    MvPolynomial.map (σ v).toRingHom (contract row col r f a (P v.val i j))
  have hclose (v : ↥s) (i : X) (j : Y) :
      ‖σ v (A i j) - eval (z v) (p v i j)‖ ≤ δ v := by
    rw [hA]
    exact contract_error row col r f a (σ v) (z v) (hz v) (P v.val i j)
      (original v i j) (ultra v) (hd v).le (he v i j)
  refine all_grid_residual s R K (fun v => (σ v).toRingHom) hσ ultra hr t d p hp z
    (fun v _ i => σ v (gridNode F i)) (fun v _ => gridNode_injective (σ v).toRingHom _)
    (fun v => A.map (σ v)) B δ hB hd hf ?_ hclose
    (fun ij => pathTensor A ij.1 ij.2) (fun m => markedPaths row col r f a t d (P m))
    ?_ ?_ q ξ bound hm hsize hscale
  · intro v i j
    change ‖eval (z v) (p v i j)‖ ≤ B v
    have h := (ultra v (σ v (A i j)) (-(σ v (A i j) - eval (z v) (p v i j)))).trans
      (max_le (hf v i j) (by rw [norm_neg]; exact (hclose v i j).trans (hδ v)))
    simpa only [← sub_eq_add_neg, sub_sub_cancel] using h
  · intro v ij
    simp only [pathTensor, Matrix.of_apply, Matrix.map_apply, map_prod]
    rfl
  · intro v u ij
    simp only [markedPaths, pathTensor, Matrix.of_apply, Matrix.map_apply, map_prod, p]
    refine Finset.prod_congr rfl ?_
    intro k _
    have hh : (σ v).toRingHom.comp (eval (fun i => gridNode F (u i))) =
        (eval (fun i => σ v (gridNode F (u i)))).comp
          (MvPolynomial.map (σ v).toRingHom) := by
      ext i <;> simp
    exact DFunLike.congr_fun hh _

end
end Q484.HeightGrid

