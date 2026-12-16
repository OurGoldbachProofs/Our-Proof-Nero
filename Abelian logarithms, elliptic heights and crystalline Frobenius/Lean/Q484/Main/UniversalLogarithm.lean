import Q484.Main.ObstructionArithmetic
import Q484.Main.NoArithmeticTowers
import Q484.Main.JetSpectralPlane
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open Q484.AddChange Q484.PositiveSection


open Q484.Mixed
open Q484.Tensor Q484.Spectral Q484.Arch

/-- The literature inputs for the logarithm theorem. Each field is an
independent statement about the indicated geometric or arithmetic objects. -/
structure LogarithmReferences : Prop where
  periods : bostPeriodComparison
  projective : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), ProjectiveEmbedding A
  finiteFlat : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), A.MilneFiniteFlat
  dimension : ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    (A : AbelianVariety Ω), Q484.Rank.BostDimension A
  torsion : ∀ (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L], powerTorsionSource K L
  distance : corpetModel
  comparison : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), GGKComparison (K := K) A
  heights : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K), SilvermanHeight (K := K) A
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

/-- The universal-extension assertion of Theorem 1.1, simultaneously at all primes. -/
theorem universal_logarithm (refs : LogarithmReferences)
    (targets : Set ImageTarget) (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (T : ImageTarget) (hT : T.ordinary) (embedding : ℝ × ℝ → T.Y)
    (iso : ∀ x y, T.dist (embedding x) (embedding y) = cartesianLength x y) :
    allPlacesUniversalLogarithm := by
  classical
  by_contra failure
  let planes := jet_spectral_plane targets ord ext flux T hT embedding iso
  obtain ⟨Ω,_,_,_,_,p,hp,L,_,_,_,_,_,_,K,_,_,_,_,_,_,_,_,_,A,E,n,ne,c,l,
    dense,hi,hu,hgu,hc,hgc,hl,periods,exp,basis,comparison,good,onto,hexp,inc,ht,hev,
    e,he,h0,ha,hder,han,hn,ultra,hmax,lies,construct⟩ :=
      obstruction_arithmetic refs.periods planes refs.ball failure
  let place := markedPlace (algebraMap K L)
  have dim := refs.dimension (baseChangeAbelian Ω A)
  have cnt := refs.torsion K L
  have hh := refs.comparison A
  have towers := construct (refs.projective A) (refs.finiteFlat A) dim cnt refs.distance hh
    (fun u _ i q => refs.characterBound E u i q) (fun R => refs.division Ω A (E.project (fieldSource K) R))
    (refs.model A) (by
      letI : IsGalois K Ω := { }
      exact refs.normalization Ω A)
  have hdim := Q484.Division.parameter_dimension Ω E dim hgu c good hgc
  have hpos : 0 < n := Nat.zero_lt_of_lt (Classical.choice ne).isLt
  exact no_arithmetic_towers E c good exp basis p place e l hc he h0 ha hder (han c) hexp
    onto hl hn rfl (fun σ => @periods σ.toAlgebra) (powerTorsionSource_descend Ω cnt) hh
    hpos hdim refs.ball (refs.heights A) targets ord ext flux T hT embedding iso towers

end Q484.Main
#print axioms Q484.Main.universal_logarithm
