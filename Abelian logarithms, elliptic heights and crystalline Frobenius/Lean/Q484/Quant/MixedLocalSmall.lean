import Q484.Mixed.MarkedGrid
import Q484.Quant.SmallInput

open CategoryTheory AlgebraicGeometry NormedSpace
open scoped CategoryTheory.MonObj
namespace Q484.Quant
open Q484.Mixed
open NumberField IsDedekindDomain MvPolynomial Q484.Geometry Q484.Readout Q484.Division


theorem mixed_local_norm {K L F Idx : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [Field F] [Algebra K F] (σ : F →ₐ[K] L)
    (x : Idx → closureField σ) (z : Idx → L)
    (hx : (closureField σ).val ∘ x = z) (P : MvPolynomial Idx ℚ) :
    ‖aeval x P‖ = ‖aeval z P‖ := by
  let ρ := (closureField σ).val.restrictScalars ℚ
  have he : ρ.comp (aeval (R := ℚ) x) = aeval (R := ℚ) z := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun hx i
  exact congrArg (fun a : L => ‖a‖) (DFunLike.congr_fun he P)

set_option maxHeartbeats 1600000 in
theorem mixed_local_small {K Ω L I T : Type} [Field K] [NumberField K] [Field Ω] [NontriviallyNormedField L]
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

    [DecidableEq I] [DecidableEq T] {r u : ℕ} {exponent : ℝ}
    (data : QuantitativeInput r u exponent (Sum.elim v w)) (small : data.SmallValue)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹) :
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
      (∀ P : MvPolynomial (I ⊕ T) ℚ, ‖aeval (x s) P‖ = ‖aeval (Sum.elim v w) P‖) ∧
      (∀ n, 0 < ‖aeval (x s) (MvPolynomial.map (algebraMap ℤ ℚ) (data.f n))‖ ∧
        (2 : ℝ) ^ (Real.log (coeffHeight (data.f n)) ^ exponent) <
          -Real.log ‖aeval (x s) (MvPolynomial.map (algebraMap ℤ ℚ) (data.f n))‖) ∧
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
  intro place
  letI := markedPlace_isMaximal (algebraMap K L) (Fact.out : p.Prime) hn
  letI := markedPlace_liesOver (algebraMap K L) (Fact.out : p.Prime) hn
  obtain ⟨σ,x,z,hz,hz',b,hb⟩ :=
    marked_grid E hM R D expE onto ker Q hQ label hlab hi ho expA v w hp hs
      c l hl g hg hv hw 0 (map_zero _) hn
  refine ⟨σ,x,z,hz,hz',b,?_⟩
  intro s
  letI := closureFieldAlgebra (σ s)
  obtain ⟨hd,ha,hx,_,rest⟩ := hb s
  have he := mixed_local_norm (σ s) (x s) (Sum.elim v w) hx
  refine ⟨hd,ha,hx,he,?_,rest⟩
  intro n
  rw [he]
  exact small n

end Q484.Quant
