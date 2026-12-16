import Q484.Mixed.MixedStableSelection
import Q484.Mixed.MarkedGrid
import Q484.Mixed.SelectedCoprime
import Q484.Mixed.ReceivingGrid
import Q484.Division.Places
import Q484.Mixed.ReceivingFamily
import Q484.Mixed.ReceivingLevel
import Q484.Mixed.ReceivingVectorRows
import Q484.Mixed.AvailFromLabels
import Q484.Mixed.AvailComponents
import Q484.Mixed.MarkedRows

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Filter Q484.Main Q484.Stopping Q484.Scales NumberField IsDedekindDomain MvPolynomial Q484.Geometry Q484.Readout Q484.Division

set_option maxHeartbeats 1600000 in
theorem selected_marked_grid {K Ω L I T : Type} [Field K] [NumberField K] [Field Ω] [NontriviallyNormedField L]
    [CharZero L] [Algebra K Ω] [Algebra K L] [Algebra Ω L] [IsScalarTower K Ω L]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    [CharZero Ω] [IsAlgClosed Ω] [Fintype I] [Fintype T]
    {A : AbelianVariety K} (E : VectorExtension A) (hM : A.MilneFiniteFlat)
    (R : E.points × Additive (T → Kˣ))
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (expA : (I → L) → E.ambientPoints L) (v : I → L) (w : T → L)
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    [CompleteSpace L] [IsUltrametricDist L] [IsAlgClosed L]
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
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
    {m B d : ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ} {y u : I ⊕ T → ℂ}
    {j q : ℕ → ℕ} {δ : ℝ}
    (sel : ∀ᶠ r in atTop, SelectedAt m τ U y p B d r (j r) (q r))
    (data : BoundedWitness (L := Ω) E T I R expE u m p B d τ U y j q δ) :
    let H := fun r => stageSystem m τ U y d (level B d) (cutoff B) r (j r)
    let pool := fun r => primeWindowSet (window B r (j r))
    ∃ W : Finset ℕ, (∀ a ∈ W, Nat.Prime a) ∧ ∃ F : ℕ → IntermediateField K Ω,
    ∃ (_nf : ∀ r, NumberField (F r)) (_fin : ∀ r, FiniteDimensional K (F r)),
    ∀ᶠ r in atTop,
    let D := F r
    letI : NumberField D := _nf r
    letI : FiniteDimensional K D := _fin r
    let N := (sampledIndex (H r) (pool r) (q r)) ^ m
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    Module.finrank K D ≤ N ^ e ∧ unramifiedOutside K D (W ∪ N.primeFactors) ∧
    (Module.finrank ℚ D : ℝ) + Q484.Division.rootDiscr D ≤ divisionBoundConstant K W * (N : ℝ) ^ (e + 1) ∧
    0 < N ∧ ¬ p ∣ N ∧ ∃ Q : vectorPoints E T D, N • Q = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω Q) = complexProductExp expE ((N : ℂ)⁻¹ • u) ∧
    ∃ label : (I ⊕ T → ZMod N) →+ vectorPoints E T D,
    (∀ a, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
      (vectorTower E T D Ω (label a)) = periodValue (complexProductExp expE) N a) ∧
    Function.Injective label ∧ (∀ t, N • t = 0 → ∃ a, label a = t) ∧
    let place := Division.markedPlace (algebraMap K L)
    letI := markedPlace_isMaximal (algebraMap K L) (Fact.out : p.Prime) hn
    letI := markedPlace_liesOver (algebraMap K L) (Fact.out : p.Prime) hn
    ∃ σ : ↥(primesOverFinset place (𝓞 D)) → D →ₐ[K] L, ∃ x : ∀ s, I ⊕ T → closureField (σ s),
      ∃ z : vectorPoints E T L, N • z = vectorMarked E T R ∧
      (∀ j : ℕ, (j • z).1 = expA (((j : L) / (N : L)) • v) ∧
        ∀ i, ((j • z).2.toMul i : L) = exp (((j : L) / (N : L)) * w i)) ∧
      ∃ b : ↥(primesOverFinset place (𝓞 D)) → I ⊕ T → ZMod N, ∀ s, letI := closureFieldAlgebra (σ s)
      DenseRange (algebraMap D (closureField (σ s))) ∧
      (∀ a : D, ‖algebraMap D (closureField (σ s)) a‖ ≤ 1 → (vPrime (NeZero.ne place) s).valuation D a ≤ 1) ∧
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
  intro H pool
  unfold BoundedWitness at data
  obtain ⟨W,hW,F,nf,fin,normal,enum,_,⟨Q,facts⟩,_⟩ := data
  refine ⟨W,hW,F,nf,fin,?_⟩
  filter_upwards [facts,eventually_selected_not_dvd (Fact.out : p.Prime) sel] with r hr hprime
  intro D N e
  letI : NumberField D := nf r
  letI : FiniteDimensional K D := fin r
  obtain ⟨hdegree,hun,hdis,hQ,hval,hpos,lab⟩ := hr
  letI : NeZero N := ⟨hpos.ne'⟩
  obtain ⟨label,hlab,hi,ho,_⟩ := lab
  refine ⟨hdegree,hun,hdis,hpos,hprime,Q r,hQ,hval,label,hlab,hi,ho,?_⟩
  exact marked_grid E hM R D expE onto ker (Q r) hQ label hlab hi ho expA v w hprime hs
    c l hl g hg hv hw P hz hn

end Q484.Mixed


