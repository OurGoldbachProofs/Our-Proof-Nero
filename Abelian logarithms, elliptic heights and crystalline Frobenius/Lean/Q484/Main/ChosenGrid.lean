import Q484.Main.SelectedRows
import Q484.Division.ParameterDimension
import Q484.Main.GeneratorMark
open Q484.Division Q484.Spread
open Q484.AddGauss Q484.Readout MvPolynomial
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem chosen_grid (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [NumberField K] [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (a : E.parameters (Fin n)) (hc : E.goodParameters a)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord a ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord a ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ V)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (l : E.points →+ (Fin n → L))
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra.IsAlgebraic K Ω] [Algebra Ω L] [IsScalarTower K Ω L] [Nonempty (Fin n)]
    (hu : (baseChangeExtension Ω E).universal)
    (haΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω a))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (fw : geometricIntersectionInput K L) (hn : Nonempty (f ⁻¹ᵁ U K i)) (hM : A.MilneFiniteFlat)
    (choose : ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        ∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) :
    ∃ B : ℝ, 0 < B ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        ∀ (k : ℕ) (m : ℕ → ℕ) (hm : ∀ᶠ r in atTop, 0 < m r ^ k ∧ ¬ p ∣ m r)
    (D : ℕ → IntermediateField K Ω)
    (hfield : ∀ᶠ r in atTop, ∃ Q : fieldRows E.total Ω,
        m r ^ k • Q = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        D r = levelField (m r ^ k) Q ∧
        (D r).fixingSubgroup = divStabilizer K Ω (m r ^ k) Q)
    (Q : ∀ r, fieldRows E.total (D r))
    (label : ∀ r, (Fin n → ZMod (m r ^ k)) →+ fieldRows E.total (D r))
    (data : ∀ᶠ r in atTop,
        m r ^ k • towerPoints K (D r) Ω E.total (Q r) = restrictPoints E.total (fieldPointArrow K Ω) P ∧
        Function.Injective (label r) ∧
        ∀ y : fieldRows E.total (D r), m r ^ k • y = 0 → ∃ x, label r x = y),
    ∃ C : ℕ, ∀ᶠ r in atTop, ∀ σ : D r →ₐ[K] L,
    ∃ b : Fin n → ZMod (m r ^ k),
      (∀ j : ℕ, Function.Bijective (fun x => x + j • b)) ∧
      (∀ (j : ℕ) x, receivingPoints E σ (j • Q r + label r x) =
        receivingPoints E σ (label r (x + j • b)) + e (((j : L) / ((m r ^ k : ℕ) : L)) • l P)) ∧
      ∀ j : ℕ, ∃ bad : Finset (Fin n → ZMod (m r ^ k)),
        bad.card * (m r ^ k)^2 ≤ 2*C * Nat.card (Fin n → ZMod (m r ^ k)) ∧
        ∀ x ∉ bad, rowBound E V X B (receivingPoints E σ (label r x)) ∧
          rowBound E V X B (receivingPoints E σ (label r (x + j • b))) ∧
          rowBound E V X B (receivingPoints E σ (j • Q r + label r x)) := by
  obtain ⟨dim,pos⟩ := Q484.Division.parameter_dimension_pos Ω E hclass hu a hc haΩ
  obtain ⟨c,B,r,_,hB,_,h⟩ :=
    generator_mark p L E a hc e he he0 ha hd han f hf i V hV haff X gen cor dense l choose
  refine ⟨B,hB,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hz,hl,hsmall,hdiv,hsep,_,bound⟩ := h W hW
  refine ⟨P,g,hP,hg,hz,hl,hsmall,hdiv,?_⟩
  intro k m hm D hfield Q label data
  exact selected_rows E f fw i hn _ pos rfl dim hM (Fact.out : p.Prime)
    P (l P) e hdiv c hsep V X B he0 bound m hm D hfield Q label data

end
end Q484.Main

