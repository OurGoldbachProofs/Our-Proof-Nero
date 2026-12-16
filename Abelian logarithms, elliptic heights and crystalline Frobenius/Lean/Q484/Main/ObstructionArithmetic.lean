import Q484.Main.ProjectiveArithmetic
import Q484.Geometry.PowerTorsionDescent
import Q484.Main.ObstructionSampledBound
import Q484.Local.PlaceEmbedding
import Q484.Main.ObstructionGrid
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
theorem obstruction_arithmetic (bost : bostPeriodComparison)
    {Γ₀ : Type} (planes : Q484.Spectral.PlanarInput Γ₀)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (failure : ¬ allPlacesUniversalLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (_ : Nonempty (Fin n)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (good : chartGood c),
      let t := baseCoordinates ℂ c good
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ e : (Fin n → L) → E.ambientPoints L, ContinuousAt e 0 ∧ e 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ e) 0) ∧
      ‖(p : L)‖ = (p : ℝ)⁻¹ ∧ ∃ _ : IsUltrametricDist L,
      ∃ (_ : (markedPlace (algebraMap K L)).IsMaximal)
        (_ : (markedPlace (algebraMap K L)).LiesOver (Ideal.span {(p : ℤ)})),
      (ProjectiveEmbedding A → A.MilneFiniteFlat →
      Q484.Rank.BostDimension (baseChangeAbelian Ω A) →
      powerTorsionSource K L → corpetModel → GGKComparison (K := K) A →
      (∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
        (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)), Q484.ChartFull.characterSection84 E u i q) →
      (∀ R : E.points, DenseRange (fun j : ℤ =>
        pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
        CD17 A (E.project (fieldSource K) R) Ω) →
      milneGoodModel A → (letI : IsGalois K Ω := { }; milneNormalization Ω A) →
        arithmeticTowers (Ω := Ω) E c good exp basis p (markedPlace (algebraMap K L)) e l) := by
  obtain ⟨Ω,_,_,_,_,p,hp,L,_,_,_,_,_,_,K,_,_,_,_,_,_,_,_,_,A,E,n,ne,c,l,
    dense,hi,hu,hgu,hc,hgc,hl,periods,exp,basis,comparison,good,onto,hexp,inc,ht,hev,
    e,he,h0,ha,hder,han,model⟩ := obstruction_sampledBound bost failure
  have hn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,p,hp,
    L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,A,E,n,ne,c,l,dense,hi,hu,hgu,hc,hgc,hl,periods,
    exp,basis,comparison,good,onto,hexp,inc,ht,hev,e,he,h0,ha,hder,han,hn,inferInstance,
    markedPlace_isMaximal (algebraMap K L) hp.out hn,
    markedPlace_liesOver (algebraMap K L) hp.out hn,?_⟩
  intro projective finite dim count cor hg fw cd goodModel normal
  letI : (markedPlace (algebraMap K L)).IsMaximal := markedPlace_isMaximal (algebraMap K L) hp.out hn
  letI : (markedPlace (algebraMap K L)).LiesOver (Ideal.span {(p : ℤ)}) :=
    markedPlace_liesOver (algebraMap K L) hp.out hn
  exact projective_arithmetic E cd hi finite goodModel normal c good exp hexp onto basis comparison
    inc (p := p) e l (model projective finite dim count cor hg fw) hgu hgc dim hn
    (markedPlace (algebraMap K L)) rfl (fun σ => @periods σ.toAlgebra)
    (Q484.Local.powerTorsionSource_descend Ω count) hg planes ball

end Q484.Main
