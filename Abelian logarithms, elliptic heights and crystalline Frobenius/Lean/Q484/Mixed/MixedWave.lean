import Q484.Mixed.MixedMatrix
import Q484.Mixed.MaskMatrix
import Q484.Mixed.SumMatrix
import Q484.Mixed.MarkPermutation

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open MvPolynomial Q484.Geometry Q484.Readout Q484.HeightGrid Q484.Local NormedSpace

variable {K F L I T : Type} [Field K] [Field F] [Algebra K F] [NontriviallyNormedField L]
  [Algebra K L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L] [Fintype I] [Fintype T]
  {A : AbelianVariety K} (E : VectorExtension A) {N p : ℕ}
  {J U G D W : Type}

set_option maxHeartbeats 2200000 in
theorem mixed_wave (σ : F →ₐ[K] L) (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (hN : ¬ p ∣ N)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (b : I ⊕ T → ZMod N) (z : vectorPoints E T L)
    (hz : ∀ j : ℕ, ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i))
    (shift : ∀ j : ℕ, ∀ x, receivingVector E T σ (j • Q + label x) =
      j • z + receivingVector E T σ (label (x + j • b)))
    (index : (G × D) ≃ J × (I ⊕ T → ZMod N) × U) (row : J → ℕ)
    (s : Finset W) (a : W → J → U → J → U → T → ℤ)
    (base : W → J → U → J → U → E.ambientPoints L → L)
    (P : W → J → U → J → U → (I ⊕ T → ZMod N) → ℕ → MvPolynomial (I ⊕ T) F)
    (extra cut : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ t ∈ s, ∀ i k j l x h, (P t i k j l x h).totalDegree ≤ h + extra)
    (hs : ∀ t ∈ s, ∀ i k j l x, HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
        (P t i k j l x h))) (base t i k j l (row i • z + receivingVector E T σ (label x)).1))
    (hb : ∀ t ∈ s, ∀ i k j l x h, ‖eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
      (P t i k j l x h))‖ ≤ B * (1/2 : ℝ)^h) :
    let polynomials : W → Matrix (G × D) (G × D) (MvPolynomial (I ⊕ T) F) :=
      fun t => Matrix.of fun i j =>
        jetCut (layerProduct (P t (index i).1 (index i).2.2 (index j).1 (index j).2.2 (index i).2.1)
          (characterLayer I (row (index i).1) N (label (index i).2.1).2.toMul
            (a t (index i).1 (index i).2.2 (index j).1 (index j).2.2))) cut
    let values : W → Matrix (G × D) (G × D) L := fun t => Matrix.of fun i j =>
      let Y := receivingVector E T σ (row (index i).1 • Q + label (index i).2.1)
      base t (index i).1 (index i).2.2 (index j).1 (index j).2.2 Y.1 *
        ∏ k, (Y.2.toMul k : L) ^ a t (index i).1 (index i).2.2 (index j).1 (index j).2.2 k
    let π := markPermutation index row b
    let raw := maskMatrix (fun i j => i.1 = j.1) (∑ t ∈ s, polynomials t)
    let original := maskMatrix (fun i j => (π i).1 = (π j).1) (∑ t ∈ s, values t)
    (∀ i j, i.1 ≠ j.1 → raw i j = 0) ∧
    (∀ i j, (π i).1 ≠ (π j).1 → original i j = 0) ∧
    ∀ i j, (raw i j).totalDegree ≤ cut + extra ∧
      ‖(original - ((waveShear π raw).map (MvPolynomial.map σ.toRingHom)).map
        (eval (Sum.elim v w))) i j‖ ≤ B * (1/2 : ℝ)^(cut+1) ∧ ‖original i j‖ ≤ B := by
  intro polynomials values π raw original
  have he : 0 ≤ B * (1/2 : ℝ)^(cut+1) := by positivity
  refine block_masked_matrix (∑ t ∈ s, polynomials t) (∑ t ∈ s, values t) π
    σ.toRingHom (Sum.elim v w) he hB ?_
  refine sum_matrix s polynomials values π σ.toRingHom (Sum.elim v w) he hB ?_
  intro t ht
  exact mixed_matrix E σ hp hsmall hr hr1 hrp v w hw hN label Q b z hz shift
    index row (a t) (base t) (P t) extra cut B hB (hdeg t ht) (hs t ht) (hb t ht)

end Q484.Mixed
