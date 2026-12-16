import Q484.Mixed.ReceivingFamily
import Q484.Mixed.ReceivingLevel
import Q484.Mixed.ReceivingVectorRows
import Q484.Mixed.AvailFromLabels
import Q484.Mixed.AvailComponents
import Q484.Mixed.MarkedRows

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open NumberField IsDedekindDomain MvPolynomial Q484.Geometry Q484.Readout Q484.Division

set_option maxHeartbeats 1600000 in
theorem receiving_grid {K Ω L I T S : Type} [Field K] [NumberField K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω] [Fintype I] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ)) (D : IntermediateField K Ω)
    [NumberField D] [FiniteDimensional K D]
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    {N : ℕ} [NeZero N] (Q : vectorPoints E T D) (hQ : N • Q = vectorMarked E T R)
    (label : (I ⊕ T → ZMod N) →+ vectorPoints E T D)
    (hlab : ∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w)
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (expA : (I → L) → E.ambientPoints L) (v : I → L) (w : T → L)
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    [CompleteSpace L] [IsUltrametricDist L] [IsAlgClosed L] (hp : ¬ p ∣ N)
    (hs : ∀ n : ℕ, ¬ p ∣ n → ∃ z : vectorPoints E T L,
      n • z = vectorMarked E T R ∧ ∀ j : ℕ,
      (j • z).1 = expA (((j : L) / (n : L)) • v) ∧
      ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (n : L)) * w i))
    (c : E.parameters I)
    (l : E.points →+ (I → L)) (hl : E.normalizedLog p c l)
    (g : Kˣ →* Multiplicative L) (hg : NormalizedLog p (algebraMap K L) g)
    (hv : l R.1 = v) (hw : (fun i => (g (R.2.toMul i)).toAdd) = w)
    (P : MvPolynomial (I ⊕ T) ℚ)
    (hz : aeval (Sum.elim (l R.1) (fun i => (g (R.2.toMul i)).toAdd)) P = 0)
    (place : S → HeightOneSpectrum (𝓞 D))
    [∀ s, (place s).asIdeal.LiesOver (Division.markedPlace (algebraMap K L))] :
    ∃ σ : S → D →ₐ[K] L, ∃ x : ∀ s, I ⊕ T → closureField (σ s),
      ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
      ∃ b : S → I ⊕ T → ZMod N, ∀ s, letI := closureFieldAlgebra (σ s)
      DenseRange (algebraMap D (closureField (σ s))) ∧
      (∀ a : D, ‖algebraMap D (closureField (σ s)) a‖ ≤ 1 → (place s).valuation D a ≤ 1) ∧
      (closureField (σ s)).val ∘ x s = Sum.elim v w ∧
      aeval (x s) P = 0 ∧
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b s)) ∧
      (∀ (j : ℕ) x,
        receivingVector E T (σ s) (j • Q + label x) =
          j • z + receivingVector E T (σ s) (label (x + j • b s)) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hd : ℓ ∣ N) (S : (I ⊕ T) → (I ⊕ T) → ZMod N),
          residueRow hd j (x + j • b s) S =
            coordinateShear (fun i => ZMod.castHom hd (ZMod ℓ) (b s i))
              (residueRow hd j x S)) ∧
      ∀ (j : ℕ) (Y : vectorPoints E T L), N • Y = j • vectorMarked E T R →
        ∃! x, Y = j • z + receivingVector E T (σ s) (label x) := by
  obtain ⟨σ,x,hx⟩ := receiving_family E c l hl g hg R P hz place
  obtain ⟨z,hz₁,hrows,ht⟩ := receiving_level E hM R D expE onto ker Q hQ label hlab hi ho expA v w hp hs
  choose b hb hm hu using fun s => ht (σ s)
  refine ⟨σ,x,z,hz₁,hrows,b,?_⟩
  intro s
  obtain ⟨hd,hc,hx₁,hp₁⟩ := hx s
  rw [hv,hw] at hx₁
  exact ⟨hd,hc,hx₁,hp₁,hb s,hm s,hu s⟩

end Q484.Mixed
