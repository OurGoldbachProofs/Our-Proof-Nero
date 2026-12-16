import Q484.Main.SmallMark
import Q484.Main.MultipleFailure
import Q484.Main.ChartPeriods

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Main
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

/-- Bost, §§4.2–4.3 and (5.17), at an arbitrary complex embedding. -/
def bostPeriodComparison : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (Ω : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (A : AbelianVariety K) (E : VectorExtension A),
    (baseChangeExtension Ω E).universal → bostPeriods E

/-- The complex uniformization and the p-adic exponential are fixed on
the same model before choosing the neighbourhood and the marked point. -/
theorem obstruction (bost : bostPeriodComparison) (failure : ¬ allPlacesUniversalLogarithm) :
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
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ e : (Fin n → L) → E.ambientPoints L, ContinuousAt e 0 ∧ e 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ e) 0) ∧
        ∀ W ∈ 𝓝 (0 : Fin n → L),
    ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
      DenseRange (fun m : ℤ => pointSupport A.variety
        (m • E.project (fieldSource K) P).toMul) ∧
      g ≠ 0 ∧ aeval (l P) g = 0 ∧
      e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
      ∀ N : ℕ, ¬ p ∣ N →
        N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P) := by
  obtain ⟨Ω,_,_,_,_,p,_,L,_,_,_,_,_,_,K,_,_,_,_,_,_,_,_,_,A,E,n,ne,c,l,R,f,
    dense,hi,hu,hgu,hc,hgc,hl,hd,hf,hz⟩ := multiple_equation_of_failure failure
  obtain ⟨exp,basis,comparison,t,onto,hexp,inc,ht,hev⟩ :=
    chart_periods E c hc (bost K Ω A E hgu)
  obtain ⟨e,he,h0,ha,hder,han⟩ := E.local_exp_all p L c hc
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,p,inferInstance,
    L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,A,E,n,ne,c,l,dense,hi,hu,hgu,hc,hgc,hl,?_,
    exp,basis,comparison,t,onto,hexp,inc,ht,hev,e,he,h0,ha,hder,han,?_⟩
  · intro _
    exact bost K Ω A E hgu
  · exact small_mark E p c hc l hl R hd f hf hz e he h0 ha hder (han c)

end Q484.Main
