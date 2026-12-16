import Q484.HeightGrid.MarkWordError
import Q484.Smooth.SliceWord
namespace Q484.ExtensionsFull
open Q484.Tensor Q484.HeightGrid Q484.Smooth MvPolynomial
set_option maxHeartbeats 3000000

theorem sliceReceiver {F K X Y V : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [Fintype X] [DecidableEq X] {n d : ℕ}
    (σ : F →+* K) (x : V → K)
    (ops : Fin n × Bool → Matrix X X F)
    (approx : Fin n × Bool → Matrix X X (MvPolynomial V F))
    (out : Matrix Y X F) (input : Matrix X Y F)
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 1 ≤ B) (hd : 0 ≤ δ) (hdB : δ ≤ B)
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ A) (hi : ∀ i j, ‖σ (input i j)‖ ≤ A)
    (hm : ∀ t i j, ‖σ (ops t i j)‖ ≤ B)
    (he : ∀ t i j, ‖σ (ops t i j) - eval x (MvPolynomial.map σ (approx t i j))‖ ≤ δ)
    (hdeg : ∀ t i j, (approx t i j).totalDegree ≤ d) :
    let orig := sliceMatrix ops word out input
    let poly := sliceMatrix approx word (out.map C) (input.map C)
    ∀ i j, (poly i j).totalDegree ≤ (n+2)*d ∧
      ‖σ (orig i j)‖ ≤ A * (B^n * A) ∧
      ‖σ (orig i j) - eval x (MvPolynomial.map σ (poly i j))‖ ≤ A * (δ * B^n * A) := by
  intro orig poly i j
  let φ := (eval x).comp (MvPolynomial.map σ)
  let M := fun t => (ops t).map σ
  let D := fun t => (approx t).map φ
  have hD (t i j) : ‖D t i j‖ ≤ B := by
    have h := IsUltrametricDist.norm_add_le_max (σ (ops t i j)) (-(σ (ops t i j) - D t i j))
    rw [norm_neg,← sub_eq_add_neg,sub_sub_cancel] at h
    exact h.trans (max_le (hm t i j) ((he t i j).trans hdB))
  have hmap : orig.map σ = sliceMatrix M word (out.map σ) (input.map σ) :=
    sliceMatrix_map σ ops word out input
  have hp : poly.map φ = sliceMatrix D word (out.map σ) (input.map σ) := by
    unfold poly
    rw [sliceMatrix_map]
    have hem (z : F) : φ (C z) = σ z := by simp [φ]
    have aux {I J : Type} (P : Matrix I J F) : (P.map C).map φ = P.map σ := by
      ext a b : 1
      exact hem _
    rw [aux,aux]
  refine ⟨sliceMatrix_degree_const approx word out input (fun w => (word_length w).le) hdeg i j,?_⟩
  change ‖orig.map σ i j‖ ≤ _ ∧ ‖orig.map σ i j - poly.map φ i j‖ ≤ _
  rw [hmap,hp]
  refine ⟨?_,mark_slice_error word n (fun w => (word_length w).le) hB hd
    (M := M) hm hD he hA ho hi i j⟩
  have hb := zero_le_one.trans hB
  have hbnd (a b : X) : ‖((word i.1).map M).prod a b‖ ≤ B^n := by
    simpa only [word_length] using mark_word_bound (M := M) hB hm (word i.1) a b
  exact mark_mul_bound (P := out.map σ) (Q := ((word i.1).map M).prod * input.map σ)
    hA (mul_nonneg (pow_nonneg hb n) hA) ho
    (mark_mul_bound (P := ((word i.1).map M).prod) (Q := input.map σ)
      (pow_nonneg hb n) hA hbnd hi) i.2 j

#print axioms sliceReceiver
end Q484.ExtensionsFull
