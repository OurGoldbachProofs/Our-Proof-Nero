import Q484.Mixed.ReceivingLayer
import Q484.HeightGrid.JetTail

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open MvPolynomial Q484.Geometry Q484.Readout Q484.HeightGrid NormedSpace

variable {K F L I T : Type} [Field K] [Field F] [Algebra K F] [NontriviallyNormedField L]
  [Algebra K L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] [Fintype I] [Fintype T]
  {A : AbelianVariety K} (E : VectorExtension A) {N p : ℕ}

set_option maxHeartbeats 1800000 in
theorem mixed_entry (σ : F →ₐ[K] L) (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (b : I ⊕ T → ZMod N) (z : vectorPoints E T L)
    (hz : ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i))
    (shift : ∀ x, receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + j • b)))
    (base : E.ambientPoints L → L)
    (P : (I ⊕ T → ZMod N) → ℕ → MvPolynomial (I ⊕ T) F) (extra cut : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ x h, (P x h).totalDegree ≤ h + extra)
    (hs : ∀ x, HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom (P x h)))
      (base (j • z + receivingVector E T σ (label x)).1))
    (hb : ∀ x h, ‖eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom (P x h))‖ ≤ B * (1/2 : ℝ)^h) :
    let φ := (eval (Sum.elim v w)).comp (MvPolynomial.map σ.toRingHom)
    let raw := fun x => jetCut (layerProduct (P x) (characterLayer I j N (label x).2.toMul a)) cut
    ∀ x, let Y := receivingVector E T σ (j • Q + label x)
         let value := base Y.1 * ∏ i, (Y.2.toMul i : L) ^ a i
         (raw x).totalDegree ≤ cut + extra ∧
         ‖value - φ (raw (x + j • b))‖ ≤ B * (1/2 : ℝ)^(cut+1) ∧ ‖value‖ ≤ B := by
  intro φ raw x Y value
  have aux (y : I ⊕ T → ZMod N) := receiving_layer E σ hp hsmall hr hr1 hrp v w hw a hN j
    label y z hz (P y) extra B _ (hdeg y) (hs y) (hb y)
  refine ⟨jetCut_degree _ cut extra (fun h _ => (aux x).1 h),?_⟩
  obtain ⟨_,series,gauss⟩ := aux (x + j • b)
  unfold value Y
  rw [shift]
  exact jetCut_error (fun x y => IsUltrametricDist.norm_add_le_max x y)
    _ φ cut B (1/2) hB (by norm_num) (by norm_num) gauss _ series

end Q484.Mixed
