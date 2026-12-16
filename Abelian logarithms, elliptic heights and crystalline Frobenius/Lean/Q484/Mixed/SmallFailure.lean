import Q484.Mixed.MixedEquation
import Q484.Mixed.MarkedEquation
open Topology NormedSpace
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout MvPolynomial
set_option maxHeartbeats 1600000

/-- A failed geometric assertion produces one rational relation with
positive arity. Its field of definition carries the marked point,
the coordinate system and both scalar towers. -/
theorem small_mixed_failure (failure : ¬ allPlacesMixedLogarithm) :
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
      ∀ (_ : A.MilneFiniteFlat) (d : ℕ), 0 < d → ∀ V ∈ 𝓝 (0 : L),
      ∃ e k : ℕ, 0 < e ∧ 0 < k ∧ d ∣ k ∧ ∃ v : T → ℤ,
      ∃ M : E.points × Additive (T → Kˣ),
        M.1 = (e * k) • R ∧
        DenseRange (fun n : ℤ => pointSupport A.variety
          (n • E.project (fieldSource K) M.1).toMul) ∧
        (∀ i, u ^ v i ∈ Subgroup.zpowers u) ∧
        (∀ m : T → ℤ, (∏ i, (a i ^ e) ^ m i) ∈ (⊥ : Subgroup Kˣ) ⊔ Subgroup.zpowers u → m = 0) ∧
        M.2.toMul = (fun i => (a i ^ e / u ^ v i) ^ k) ∧
        (∀ i, (g (M.2.toMul i)).toAdd ∈ V ∧
          exp (g (M.2.toMul i)).toAdd = algebraMap K L (M.2.toMul i : K) ∧
          g (M.2.toMul i) = (g (a i)) ^ (e * k)) ∧
        ∃ r : MvPolynomial (Fin n ⊕ T) ℚ, r ≠ 0 ∧
          aeval (Sum.elim (l M.1) (fun i => (g (M.2.toMul i)).toAdd)) r = 0 := by
  obtain ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,t,ne,c,l,R,u,a,g,f,dense,hi,hu,hu',hc,hc',hl,hd,hp',ha,hg,hf,hzero⟩ :=
      mixed_equation_of_failure failure
  refine ⟨Ω,fΩ,cΩ,acΩ,algΩ,p,hp,L,fL,cL,nL,cpL,acL,aL,K,fK,nK,aK,acK,bK,tK,
    σ,τ,tC,A,E,n,T,t,ne,c,l,R,u,a,g,dense,hi,hu,hu',hc,hc',hl,hd,hp',ha,hg,?_⟩
  intro milne d hd' V hV
  letI : IsUltrametricDist L := (Q484.Geometry.local_norm p L).1
  exact marked_equation E milne R hd (algebraMap K L) u hp' a ha g hg l f hf hzero d hd' V hV

end Q484.Mixed
