import Q484.Mixed.MixedWave
import Q484.Mixed.WaveFamily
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
theorem mixed_wave_family {S H : Type} (σ : S → F →ₐ[K] L) (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (w : T → L)
    (hw : ∀ i, ‖w i‖ ≤ r / 2) (hN : ¬ p ∣ N)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T F)
    (Q : vectorPoints E T F) (b : S → I ⊕ T → ZMod N) (z : vectorPoints E T L)
    (hz : ∀ j : ℕ, ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i))
    (shift : ∀ q, ∀ j : ℕ, ∀ x, receivingVector E T (σ q) (j • Q + label x) =
      j • z + receivingVector E T (σ q) (label (x + j • b q)))
    (index : (G × D) ≃ J × (I ⊕ T → ZMod N) × U) (row : J → ℕ)

    (x : ∀ q, I ⊕ T → closureField (σ q))
    (hx : ∀ q, (closureField (σ q)).val ∘ x q = Sum.elim v w)
    (s : H → Finset W) (a : H → W → J → U → J → U → T → ℤ)
    (base : S → H → W → J → U → J → U → E.ambientPoints L → L)
    (P : H → W → J → U → J → U → (I ⊕ T → ZMod N) → ℕ → MvPolynomial (I ⊕ T) F)
    (extra : ℕ) (m prec : ℝ)
    (hdeg : ∀ u, ∀ t ∈ s u, ∀ i k j l y h, (P u t i k j l y h).totalDegree ≤ h + extra)
    (hs : ∀ q u, ∀ t ∈ s u, ∀ i k j l y, HasSum (fun h => eval (Sum.elim v w)
      (MvPolynomial.map (σ q).toRingHom (P u t i k j l y h)))
      (base q u t i k j l (row i • z + receivingVector E T (σ q) (label y)).1))
    (hb : ∀ q u, ∀ t ∈ s u, ∀ i k j l y h, ‖eval (Sum.elim v w)
      (MvPolynomial.map (σ q).toRingHom (P u t i k j l y h))‖ ≤ (2:ℝ)^m * (1/2 : ℝ)^h) :
    let polynomials : H → ℕ → W → Matrix (G × D) (G × D) (MvPolynomial (I ⊕ T) F) :=
      fun u n t => Matrix.of fun i j =>
        jetCut (layerProduct (P u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 (index i).2.1)
          (characterLayer I (row (index i).1) N (label (index i).2.1).2.toMul
            (a u t (index i).1 (index i).2.2 (index j).1 (index j).2.2))) n
    let values : S → H → W → Matrix (G × D) (G × D) L := fun q u t => Matrix.of fun i j =>
      let Y := receivingVector E T (σ q) (row (index i).1 • Q + label (index i).2.1)
      base q u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 Y.1 *
        ∏ k, (Y.2.toMul k : L) ^ a u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 k
    let π := fun q => markPermutation index row (b q)
    let raw := fun u n => maskMatrix (fun i j => i.1 = j.1) (∑ t ∈ s u, polynomials u n t)
    let original := fun q u => maskMatrix (fun i j => (π q i).1 = (π q j).1) (∑ t ∈ s u, values q u t)
    (∀ u n i j, i.1 ≠ j.1 → raw u n i j = 0) ∧
    ∃ M : ∀ q, H → Matrix (G × D) (G × D) (closureField (σ q)),
      (∀ q u, (M q u).map (closureField (σ q)).val = original q u) ∧
      ∀ n : ℕ, ⌊m + 40 * prec⌋₊ ≤ n → ∀ q u i j,
        (raw u n i j).totalDegree ≤ n + extra ∧
        ‖(M q u - ((waveShear (π q) (raw u n)).map
          (MvPolynomial.map (closureFieldMap (σ q)).toRingHom)).map (eval (x q))) i j‖ ≤
          (2:ℝ)^(-40 * prec) ∧ ‖M q u i j‖ ≤ (2:ℝ)^m := by
  intro polynomials values π raw original
  constructor
  · intro u n i j h
    simp [raw, maskMatrix, h]
  refine wave_family σ x (Sum.elim v w) hx raw π original m prec extra ?_
  intro q u n
  exact mixed_wave E (σ q) hp hsmall hr hr1 hrp v w hw hN label Q (b q) z hz
    (shift q) index row (s u) (a u) (base q u) (P u) extra n ((2:ℝ)^m) (by positivity)
    (hdeg u) (hs q u) (hb q u)

end Q484.Mixed
