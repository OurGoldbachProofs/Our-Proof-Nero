import Q484.Mixed.MixedEntry
import Q484.Mixed.MarkPermutation

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open MvPolynomial Q484.Geometry Q484.Readout Q484.HeightGrid Q484.Local NormedSpace

variable {K F L I T : Type} [Field K] [Field F] [Algebra K F] [NontriviallyNormedField L]
  [Algebra K L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] [Fintype I] [Fintype T]
  {A : AbelianVariety K} (E : VectorExtension A) {N p : ℕ}
  {J U X : Type}

set_option maxHeartbeats 2200000 in
theorem mixed_matrix (σ : F →ₐ[K] L) (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (hN : ¬ p ∣ N)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (b : I ⊕ T → ZMod N) (z : vectorPoints E T L)
    (hz : ∀ j : ℕ, ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i))
    (shift : ∀ j : ℕ, ∀ x, receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + j • b)))
    (index : X ≃ J × (I ⊕ T → ZMod N) × U) (row : J → ℕ)
    (a : J → U → J → U → T → ℤ)
    (base : J → U → J → U → E.ambientPoints L → L)
    (P : J → U → J → U → (I ⊕ T → ZMod N) → ℕ → MvPolynomial (I ⊕ T) F)
    (extra cut : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ i k j l x h, (P i k j l x h).totalDegree ≤ h + extra)
    (hs : ∀ i k j l x, HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
        (P i k j l x h))) (base i k j l (row i • z + receivingVector E T σ (label x)).1))
    (hb : ∀ i k j l x h, ‖eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
      (P i k j l x h))‖ ≤ B * (1/2 : ℝ)^h) :
    let raw : Matrix X X (MvPolynomial (I ⊕ T) F) := Matrix.of fun i j =>
      jetCut (layerProduct (P (index i).1 (index i).2.2 (index j).1 (index j).2.2 (index i).2.1)
        (characterLayer I (row (index i).1) N (label (index i).2.1).2.toMul
          (a (index i).1 (index i).2.2 (index j).1 (index j).2.2))) cut
    let original : Matrix X X L := Matrix.of fun i j =>
      let Y := receivingVector E T σ (row (index i).1 • Q + label (index i).2.1)
      base (index i).1 (index i).2.2 (index j).1 (index j).2.2 Y.1 *
        ∏ t, (Y.2.toMul t : L) ^ a (index i).1 (index i).2.2 (index j).1 (index j).2.2 t
    let π := markPermutation index row b
    ∀ i j, (raw i j).totalDegree ≤ cut + extra ∧
      ‖(original - ((waveShear π raw).map (MvPolynomial.map σ.toRingHom)).map
        (eval (Sum.elim v w))) i j‖ ≤ B * (1/2 : ℝ)^(cut+1) ∧ ‖original i j‖ ≤ B := by
  intro raw original π i j
  have h := mixed_entry E σ hp hsmall hr hr1 hrp v w hw
    (a (index i).1 (index i).2.2 (index j).1 (index j).2.2) hN (row (index i).1)
    label Q b z (hz _) (shift _) (base (index i).1 (index i).2.2 (index j).1 (index j).2.2)
    (P (index i).1 (index i).2.2 (index j).1 (index j).2.2) extra cut B hB
    (hdeg _ _ _ _) (hs _ _ _ _) (hb _ _ _ _) (index i).2.1
  simp only [Matrix.sub_apply,Matrix.map_apply,waveShear,Matrix.submatrix_apply,raw,
    Matrix.of_apply,π,markPermutation_apply]
  exact h

end Q484.Mixed
