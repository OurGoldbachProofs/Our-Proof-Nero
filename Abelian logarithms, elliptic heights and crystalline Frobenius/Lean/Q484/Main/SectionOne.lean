import Q484.Main.EveryBasis
import Q484.Rank.WaldschmidtOnePower
import Q484.Projection.SymmetricHeight
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology


open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Tensor Q484.Spectral Q484.Arch
open CategoryTheory.Limits Q484.Rank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- External geometric and arithmetic inputs. The fixed symmetric embedding
supplies both height estimates and projectivity. See formal/External.md. -/
structure ClassicalReferences : Prop where
  periods : bostPeriodComparison
  finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat
  dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (A : AbelianVariety Ω), Q484.Rank.BostDimension A
  torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L], powerTorsionSource K L
  distance : corpetModel
  symmetric : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SymmetricHeight (K := K) A
  characterBound : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
    (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
    (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
    Q484.ChartFull.characterSection84 E u i q
  division : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] (A : AbelianVariety K) (P : A.points),
    DenseRange (fun j : ℤ => pointSupport A.variety (j • P).toMul) → CD17 A P Ω
  model : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), milneGoodModel A
  normalization : ∀ {K : Type} [Field K] [NumberField K] (Ω : Type) [Field Ω] [CharZero Ω]
    [Algebra K Ω] [IsAlgClosure K Ω] [IsAlgClosed Ω] [IsGalois K Ω]
    (A : AbelianVariety K), milneNormalization Ω A
  ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F

theorem ClassicalReferences.inputs (r : ClassicalReferences) : LogarithmReferences where
  periods := r.periods
  projective A := (r.symmetric A).projective
  finiteFlat := r.finiteFlat
  dimension := r.dimension
  torsion := r.torsion
  distance := r.distance
  comparison A := (r.symmetric A).ggk
  heights A := (r.symmetric A).silverman
  characterBound := r.characterBound
  division := r.division
  model := r.model
  normalization := r.normalization
  ball := r.ball

/-- Theorem 1.1 for every prime, lift and pair of algebraic bases. -/
theorem theorem_one (refs : ClassicalReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety K) (E : VectorExtension A) (hu : E.universal) :
    basisLogarithmsAt K p L A E :=
  logarithms_in_every_basis refs.inputs targets ord ext flux T hT embedding iso K p L hd A E hu

/-- Corollary 1.2, assuming rational annihilators only for a single power.
The finite generation assumption is the Mordell–Weil theorem over ℚ. -/
theorem corollary_one (refs : ClassicalReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y)
    (A : AbelianVariety ℚ) (simple : simpleOnGeometricSubgroups A (AlgebraicClosure ℚ))
    [Module.Finite ℤ A.points]
    (ann : ∀ (P : AbelianVariety ℚ)
      (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety)),
      (∀ i, IsMonHom (π i)) →
      IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π) →
      rationalAnnihilators P (AlgebraicClosure ℚ)) :
    ∀ p : ℕ, ∀ [Fact p.Prime], waldschmidtAllSubgroups p A :=
  waldschmidt_of_rationalAnnihilators
    (logarithms_all_places refs.inputs targets ord ext flux T hT embedding iso).2 A simple ann

end Q484.Main
#print axioms Q484.Main.ClassicalReferences.inputs
#print axioms Q484.Main.theorem_one
#print axioms Q484.Main.corollary_one
