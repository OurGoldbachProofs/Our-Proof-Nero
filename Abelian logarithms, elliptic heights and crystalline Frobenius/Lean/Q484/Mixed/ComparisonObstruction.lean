import Q484.Mixed.ComparisonRows
import Q484.Main.Obstruction
import Q484.Mixed.MarkedRows
import Q484.Mixed.MixedEquation
import Q484.Geometry.LocalExpAll
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
namespace Q484.Mixed
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Main NormedSpace
attribute [local instance] VectorExtension.ambientTopology

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem mixed_comparison_failure (bost : bostPeriodComparison) (failure : ¬ allPlacesMixedLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (T : Type) (_ : Fintype T) (_ : Nonempty (Fin n ⊕ T)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)) (R : E.points) (u : Kˣ) (a : T → Kˣ)
      (g : Kˣ →* Multiplicative L),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      DenseRange (fun m : ℤ => pointSupport A.variety (m • E.project (fieldSource K) R).toMul) ∧
      (u : K) = p ∧ independentModP u a ∧ NormalizedLog p (algebraMap K L) g ∧
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)),
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ expA : (Fin n → L) → E.ambientPoints L, ContinuousAt expA 0 ∧ expA 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), expA (z.1 + z.2) = expA z.1 + expA z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ expA) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ expA) 0) ∧
        ∀ (_ : A.MilneFiniteFlat), ∀ W ∈ 𝓝 (0 : Fin n → L), ∀ U ∈ 𝓝 (0 : L),
    ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ ∃ v : T → ℤ,
    ∃ M : E.points × Additive (T → Kˣ),
      M.1 = (e * k) • R ∧
      DenseRange (fun n : ℤ => pointSupport A.variety
        (n • E.project (fieldSource K) M.1).toMul) ∧
      (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
      (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
      M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
      (∀ t : L, ‖t‖ ≤ 1 → t • l M.1 ∈ W) ∧
      (∀ i, (g (M.2.toMul i)).toAdd ∈ U) ∧
      (∀ N : ℕ, ¬ p ∣ N → ∃ z : vectorPoints E T L,
        N • z = vectorMarked E T M ∧ ∀ j : ℕ,
        (j • z).1 = expA (((j : L) / (N : L)) • l M.1) ∧
        ∀ i, ((j • z).2.toMul i : L) =
          NormedSpace.exp (((j : L) / (N : L)) * (g (M.2.toMul i)).toAdd)) ∧
      ∃ r : MvPolynomial (Fin n ⊕ T) ℚ, r ≠ 0 ∧
        MvPolynomial.aeval (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r = 0 ∧
      ∀ (S : Finset ℕ), (∀ q ∈ S, Nat.Prime q) →
        Q484.Division.milneMarkedField (A := A) Ω (E.project _ M.1) S →
      (∀ (F : Type) [Field F] [NumberField F] [Algebra K F] (T : Finset ℕ),
        Q484.Division.fwDifferentBound K F T) →
      ∀ c₀ : ℕ, 0 < c₀ → SchemeRemond E T M c₀ Ω →
      SelectedComparison (L := Ω) E T (Fin n) M exp basis t r p := by
  obtain ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,t,ne,c,l,R,u,a,g,f,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,hf,hzero⟩ :=
      mixed_equation_of_failure failure
  obtain ⟨ex,basis,comparison,co,onto,hexp,inc,ht,hev⟩ :=
    chart_periods E c hc (bost K Ω A E hgu)
  obtain ⟨e,he,h0,add,hder,han⟩ := E.local_exp_all p L c hc
  refine ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,t,ne,c,l,R,u,a,g,dense,hi,hu,hgu,hc,hgc,hl,hd,hp',ha,hg,?_,
    ex,basis,comparison,co,onto,hexp,inc,ht,hev,e,he,h0,add,hder,han,?_⟩
  · intro _
    exact bost K Ω A E hgu
  · intro milne
    exact comparison_rows E (Ω := Ω) milne hi R hd c hc l hl e he h0 add hder (han c)
      u hp' a ha g hg f hf hzero ex onto basis comparison inc co

end Q484.Mixed
