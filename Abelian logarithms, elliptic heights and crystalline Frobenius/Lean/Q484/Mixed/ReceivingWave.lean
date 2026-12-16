import Q484.Mixed.MixedWave
import Q484.Mixed.ReceivingLevel
import Q484.Mixed.ReceivingVectorRows
import Q484.Mixed.AvailFromLabels
import Q484.Mixed.AvailComponents
import Q484.Mixed.MarkedRows

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open MvPolynomial Q484.HeightGrid Q484.Local Q484.Geometry Q484.Readout Q484.Division

set_option maxHeartbeats 2700000 in
theorem receiving_wave {K Ω L I T : Type} [Field K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [CompleteSpace L] [IsUltrametricDist L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω] [Fintype I] [Fintype T]
    {G Z J U W : Type} {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ)) (D : IntermediateField K Ω)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {N : ℕ} [NeZero N] (Q : vectorPoints E T D) (hQ : N • Q = vectorMarked E T R)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T D)
    (hl : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (expA : (I → L) → E.ambientPoints L) (v : I → L) (w : T → L)
    {p : ℕ} (hp : ¬ p ∣ N)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = expA (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    (pPrime : p.Prime) (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (hw : ∀ i, ‖w i‖ ≤ r / 2) :
    ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
    ∀ σ : D →ₐ[K] L, ∃ b : I ⊕ T → ZMod N,
    ∀ (index : (G × Z) ≃ J × (I ⊕ T → ZMod N) × U) (row : J → ℕ)
    (s : Finset W) (a : W → J → U → J → U → T → ℤ)
    (base : W → J → U → J → U → E.ambientPoints L → L)
    (P : W → J → U → J → U → (I ⊕ T → ZMod N) → ℕ → MvPolynomial (I ⊕ T) D)
    (extra cut : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ t ∈ s, ∀ i k j l x h, (P t i k j l x h).totalDegree ≤ h + extra)
    (hs : ∀ t ∈ s, ∀ i k j l x, HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
        (P t i k j l x h))) (base t i k j l (row i • z + receivingVector E T σ (label x)).1))
    (hb : ∀ t ∈ s, ∀ i k j l x h, ‖eval (Sum.elim v w) (MvPolynomial.map σ.toRingHom
      (P t i k j l x h))‖ ≤ B * (1/2 : ℝ)^h),
    let polynomials : W → Matrix (G × Z) (G × Z) (MvPolynomial (I ⊕ T) D) :=
      fun t => Matrix.of fun i j =>
        jetCut (layerProduct (P t (index i).1 (index i).2.2 (index j).1 (index j).2.2 (index i).2.1)
          (characterLayer I (row (index i).1) N (label (index i).2.1).2.toMul
            (a t (index i).1 (index i).2.2 (index j).1 (index j).2.2))) cut
    let values : W → Matrix (G × Z) (G × Z) L := fun t => Matrix.of fun i j =>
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
  obtain ⟨z,hz,hrow,recv⟩ := receiving_level E hM R D expE onto ker Q hQ label hl hi ho expA v w hp hs
  refine ⟨z,hz,hrow,?_⟩
  intro σ
  obtain ⟨b,_,shift,_⟩ := recv σ
  refine ⟨b,?_⟩
  intro index row s a base P extra cut B hB hdeg hsum hb
  exact mixed_wave E σ pPrime hsmall hr hr1 hrp v w hw hp label Q b z
    (fun j => (hrow j).2) (fun j x => (shift j x).1) index row s a base P extra cut B hB hdeg hsum hb

end Q484.Mixed
