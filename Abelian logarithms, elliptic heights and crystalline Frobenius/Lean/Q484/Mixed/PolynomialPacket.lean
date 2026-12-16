import Q484.Mixed.ArithmeticPacket
import Q484.Mixed.SeriesPolynomial
import Q484.Mixed.AbelianRename
import Q484.Mixed.MixedWaveFamily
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
theorem polynomial_packets {S H : Type} (σ : S → F →ₐ[K] L) (hp : p.Prime)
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
    {ρ : Type} [Fintype ρ]
    (R : H → W → J → U → J → U → MvPolynomial ρ F)
    (f : J → ρ → S → E.ambientPoints L → L)
    (P₀ : J → ρ → E.ambientPoints F → ℕ → MvPolynomial I F)
    (B C m prec : ℝ) (n : ℕ) (hn : ⌊m + 40 * prec⌋₊ ≤ n)
    (hB : 0 ≤ B) (hC : 1 ≤ C)
    (hcoeff : ∀ q u, ∀ t ∈ s u, ∀ i k j l, ∀ d ∈ (R u t i k j l).support,
      ‖σ q ((R u t i k j l).coeff d)‖ ≤ B)
    (hbudget : ∀ u, ∀ t ∈ s u, ∀ i k j l, B * C ^ (R u t i k j l).totalDegree ≤ (2:ℝ)^m)
    (hd : ∀ i a y h, (P₀ i a y h).totalDegree ≤ h)
    (hseries : ∀ q i y a, HasSum (fun h => eval v
      (MvPolynomial.map (σ q).toRingHom (P₀ i a (label y).1 h)))
      (f i a q (row i • z + receivingVector E T (σ q) (label y)).1) ∧
      ∀ h, ‖eval v (MvPolynomial.map (σ q).toRingHom (P₀ i a (label y).1 h))‖ ≤
        C * (1/2 : ℝ)^h) :
    let base := fun q u t i k j l Y =>
      eval (fun a => f i a q Y) (MvPolynomial.map (σ q).toRingHom (R u t i k j l))
    let P := fun u t i k j l y =>
      seriesPolynomial (R u t i k j l) (fun a => P₀ i a (label y).1)
    let polynomials : H → ℕ → W → Matrix (G × D) (G × D) (MvPolynomial (I ⊕ T) F) :=
      fun u n t => Matrix.of fun i j =>
        jetCut (layerProduct (fun h => rename Sum.inl (P u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 (index i).2.1 h))
          (characterLayer I (row (index i).1) N (label (index i).2.1).2.toMul
            (a u t (index i).1 (index i).2.2 (index j).1 (index j).2.2))) n
    let values : S → H → W → Matrix (G × D) (G × D) L := fun q u t => Matrix.of fun i j =>
      let Y := receivingVector E T (σ q) (row (index i).1 • Q + label (index i).2.1)
      base q u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 Y.1 *
        ∏ k, (Y.2.toMul k : L) ^ a u t (index i).1 (index i).2.2 (index j).1 (index j).2.2 k
    let π := fun q => markPermutation index row (b q)
    let raw := fun u n => maskMatrix (fun i j => i.1 = j.1) (∑ t ∈ s u, polynomials u n t)
    let original := fun q u => maskMatrix (fun i j => (π q i).1 = (π q j).1) (∑ t ∈ s u, values q u t)
    (∀ u i j, i.1 ≠ j.1 → raw u n i j = 0) ∧
    ∃ M : ∀ q, H → Matrix (G × D) (G × D) (closureField (σ q)),
      (∀ q u, (M q u).map (closureField (σ q)).val = original q u) ∧
      ∀ q u i j, (raw u n i j).totalDegree ≤ n + 0 ∧
        ‖(M q u - ((waveShear (π q) (raw u n)).map
          (MvPolynomial.map (closureFieldMap (σ q)).toRingHom)).map (eval (x q))) i j‖ ≤
          (2:ℝ)^(-40 * prec) ∧ ‖M q u i j‖ ≤ (2:ℝ)^m := by
  intro base P
  have hs (q : S) (u : H) (t : W) (ht : t ∈ s u) (i : J) (k : U) (j : J) (l : U)
      (y : I ⊕ T → ZMod N) :=
    seriesPolynomial_hasSum (R u t i k j l) (fun a => P₀ i a (label y).1)
      (σ q).toRingHom v (fun a => f i a q (row i • z + receivingVector E T (σ q) (label y)).1)
      C B hC hB (hcoeff q u t ht i k j l) (fun a => (hseries q i y a).1)
      (fun a => (hseries q i y a).2)
  exact mixed_packets E σ hp hsmall hr hr1 hrp v w hw hN label Q b z hz shift index row
    x hx s a base P 0 m prec n hn
    (fun u t _ i k j l y h => seriesPolynomial_degree (R u t i k j l)
      (fun a => P₀ i a (label y).1) (fun a => hd i a (label y).1) h)
    (fun q u t ht i k j l y => (hs q u t ht i k j l y).1)
    (fun q u t ht i k j l y h => ((hs q u t ht i k j l y).2 h).trans
      (mul_le_mul_of_nonneg_right (hbudget u t ht i k j l) (by positivity)))

end Q484.Mixed
