import Q484.AddGauss.Ambient

import Q484.AddBounds.Fixed

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Q484.AddSection Q484.AddBounds Q484.AddChange

private theorem poly_ball {K Vars : Type} [Field K] (L : Type) [NormedField L]
    [Algebra K L] (R : ℝ) (P : MvPolynomial Vars K) :
    ∃ B : ℝ, ∀ x : Vars → L, (∀ j, ‖x j‖ ≤ R) → ‖MvPolynomial.aeval x P‖ ≤ B := by
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨‖algebraMap K L k‖,fun x _ => ?_⟩
    apply le_of_eq
    rw [MvPolynomial.aeval_C]
  | add P Q hp hq =>
    obtain ⟨B,hB⟩ := hp
    obtain ⟨C,hC⟩ := hq
    refine ⟨B+C,fun x hx => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hB x hx) (hC x hx))
  | mul_X P i hp =>
    obtain ⟨B,hB⟩ := hp
    refine ⟨B*R,fun x hx => ?_⟩
    rw [map_mul,MvPolynomial.aeval_X,norm_mul]
    exact mul_le_mul (hB x hx) (hx i) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))

private theorem family_ball {K Vars D : Type} [Field K] [Finite D] (L : Type)
    [NormedField L] [Algebra K L] (R : ℝ) (P : D → MvPolynomial Vars K) :
    ∃ B : ℝ, 0 < B ∧ ∀ t (x : Vars → L), (∀ j, ‖x j‖ ≤ R) →
      ‖MvPolynomial.aeval x (P t)‖ ≤ B := by
  classical
  choose C hC using fun t => poly_ball L R (P t)
  obtain ⟨B,hB⟩ := (Set.finite_range C).bddAbove
  exact ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun t x hx =>
    (hC t x hx).trans (le_max_of_le_right (hB (Set.mem_range_self t)))⟩

/-- Use the local Corpet input directly. Both polynomial families are evaluated
over the receiving field, without any global height or finite-place structure. -/
theorem local_receiving (p : ℕ) [Fact p.Prime]
    {K I D : Type} [Field K] [Fintype I] [Finite D]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L]
    {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i) ≤ V)
    (f : D → Γ(E.total.left,V))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B : ℝ, 0 < B ∧ ∀ (T : E.ambientPoints L) (n : ℕ), 0 < n → ¬ p ∣ n →
      n • T = 0 → inChart ((E.project _ T).toMul.left ≫ e) i →
      ∃ hb : T.toMul.left (⊥ : PrimeSpectrum L) ∈ V,
        ∀ j, ‖ambientEval V T.toMul hb (f j)‖ ≤ B := by
  classical
  have hu : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  obtain ⟨c,hc,hsep⟩ := torsion_separation p L A e cor dense M he i
  obtain ⟨s,hs,hz⟩ := standardSections E e
  obtain ⟨P,hP⟩ := standard_error_polynomials E e he s hs
  obtain ⟨U,hU,huP⟩ := family_ball L 1 P
  obtain ⟨Q,hQ⟩ := presentation E e he s hs hz i V hV f
  let R := max (max 1 U) c⁻¹
  have hr : 1 ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  obtain ⟨B,hB,hb⟩ := family_ball L R Q
  refine ⟨B,hB,?_⟩
  intro T n hn hpn hT hi
  let a := chosenChart e (E.project _ T)
  have hnT : n • E.project _ T = 0 := by rw [← map_nsmul,hT,map_zero]
  have hlow := hsep _ n hn hnT hi a.coord a.normed
  have hR : 1 ≤ R * ‖a.coord i‖ := (inv_mul_cancel₀ hc.ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) hlow hc.le (zero_le_one.trans hr))
  have hv : ‖chartVector E e s T a‖ ≤ R :=
    (chart_padic_torsion E e s hz p hU.le (hP L U huP) T a n hT hpn).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨hm,b,x,hx,heq⟩ := hQ L T a R hr hR hv
  refine ⟨hm,fun j => ?_⟩
  rw [← heq]
  exact hb (b,j) x hx

/-- Proposition 3.2 over finite local fields. Take K = M for data defined
over a finite extension M of ℚ_[p] embedded in the receiving field L. -/
theorem local_gauss (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (e : (Fin n → L) → E.ambientPoints L) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (ha : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (hd : HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (E.ambientCoord c ∘ e) 0)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ V)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 0 < N →
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval V (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  classical
  obtain ⟨B,hB,hb⟩ := local_receiving p L M E f hf i V hV X cor dense
  obtain ⟨r,hr,H⟩ := ambient_gauss p L E c hc e he he0 ha hd han V haff X gen B hB
  refine ⟨B,r,hB,hr,?_⟩
  intro T N hN hp ht hi
  obtain ⟨hT,hx⟩ := hb T N hN hp ht hi
  exact H T hT hx

end
end Q484.AddGauss



#print axioms Q484.AddGauss.local_gauss
