import Q484.Mixed.MixedGoodRows
import Q484.Main.SelectedRows
import Q484.Division.ParameterDimension
import Q484.Main.GeneratorMark
open Q484.Division Q484.Spread
open Q484.AddGauss Q484.Readout MvPolynomial
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem chosen_mixed_rows (p : ℕ) [Fact p.Prime]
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
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ] [Algebra.IsAlgebraic K Ω] [Algebra Ω L] [IsScalarTower K Ω L] [Nonempty (Fin n)]
    (hu : (baseChangeExtension Ω E).universal)
    (haΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω a))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (fw : geometricIntersectionInput K L) (hn : Nonempty (f ⁻¹ᵁ U K i))
    :
    ∃ (H r : ℝ) (C : ℕ), 0 < H ∧ 0 < r ∧
    ∀ {N : ℕ} [NeZero N] (_ : ¬ p ∣ N)
      {T : Type} [Fintype T] (D : IntermediateField K Ω) (emb : D →ₐ[K] L)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T D)
      (expE : (Fin n → ℂ) →+ fieldRows E.total ℂ),
      (∀ z, expE z = 0 ↔ ∀ a, ∃ m : ℤ, z a = m) →
      (∀ w, vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ)
        (vectorTower E T D Ω (label w)) = periodValue (complexProductExp expE) N w) →
      ∀ (Q : vectorPoints E T D) (z : vectorPoints E T L) (v : Fin n → L),
      (∀ t : L, ‖t‖ ≤ 1 → t • v ∈ Metric.ball 0 r) →
      ∀ (j : ℕ) (b : Fin n ⊕ T → ZMod N),
      (j • z).1 = e (((j : L) / (N : L)) • v) →
      (∀ x, receivingVector E T emb (j • Q + label x) =
        j • z + receivingVector E T emb (label (x + j • b))) →
      ∃ B : Finset (Fin n ⊕ T → ZMod N),
        B.card * N^2 ≤ 2*C * Nat.card (Fin n ⊕ T → ZMod N) ∧
        ∀ x ∉ B, rowBound E V X H (receivingVector E T emb (label x)).1 ∧
          rowBound E V X H (receivingVector E T emb (label (x + j • b))).1 ∧
          rowBound E V X H (receivingVector E T emb (j • Q + label x)).1 := by
  obtain ⟨dim,pos⟩ := Q484.Division.parameter_dimension_pos Ω E hclass hu a hc haΩ
  obtain ⟨H,r,hH,hr,series⟩ := fixed_gauss p L E a hc e he he0 ha hd han f hf i V hV haff X gen cor dense
  obtain ⟨C,rows⟩ := mixed_good_rows (p := p) (Ω := Ω) E f fw i hn _ pos rfl
  refine ⟨H,r,C,hH,hr,?_⟩
  intro N inst hp T _ D emb label expE ker hl Q z v small
  apply rows dim hp D emb label expE ker hl Q z v e V X H he0
  intro Y hY hi t ht
  have hsmall : ‖t • v‖ ≤ r := by
    exact le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using small t ht)
  have := (local_norm p L).1
  obtain ⟨hm,hseries⟩ := series Y N (NeZero.pos N) hp hY hi
  refine ⟨hm _ hsmall,fun j => ?_⟩
  obtain ⟨b,hb,heq⟩ := hseries j
  obtain ⟨hs,eq⟩ := heq _ hsmall
  rw [eq]
  exact gauss_eval b hr hH.le hb _ hsmall hs

end
end Q484.Mixed


