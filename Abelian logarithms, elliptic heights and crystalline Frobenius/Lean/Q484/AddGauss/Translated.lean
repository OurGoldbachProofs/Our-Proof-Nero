import Q484.AddGauss.LocalField
import Q484.Geometry.LocalExp

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.AddGauss
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option maxHeartbeats 1400000

/-- Proposition 3.2. Construct the exponential and bound every translated series
on one smaller closed disk. The geometric majorant also gives Tate decay. -/
theorem translated_gauss (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    [Algebra K M] [IsScalarTower K M L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) ≤ V)
    (haff : IsAffineOpen V) {σ : Type} [Fintype σ] (X : σ → Γ(E.total.left,V))
    (gen : Function.Surjective (MvPolynomial.aeval (R := K) X))
    (cor : corpetModel) (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) :
    ∃ e : (Fin n → L) → E.ambientPoints L, ContinuousAt e 0 ∧ e 0 = 0 ∧
      (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2) ∧
      HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
      AnalyticAt L (E.ambientCoord c ∘ e) 0 ∧
    ∃ B r : ℝ, 0 < B ∧ 0 < r ∧ ∀ (T : E.ambientPoints L) (N : ℕ), 0 < N →
      ¬ p ∣ N → N • T = 0 → inChart ((E.project _ T).toMul.left ≫ f) i →
      ∃ hm : ∀ z : Fin n → L, ‖z‖ ≤ r →
        (T + e z).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
      ∀ j, ∃ b : (Fin n → ℕ) → L, (∀ m, ‖b m‖ * r ^ (∑ k, m k) ≤ B * (1/2 : ℝ) ^ (∑ k, m k)) ∧
        ∀ z : Fin n → L, ∀ hz : ‖z‖ ≤ r,
        Summable (fun m => ‖b m * ∏ k, z k ^ m k‖) ∧
        ambientEval V (T + e z).toMul (hm z hz) (X j) =
          ∑' m, b m * ∏ k, z k ^ m k := by
  obtain ⟨e,he,he0,ha,hd,han⟩ := E.local_exp p L c hc
  obtain ⟨B,r,hB,hr,h⟩ := local_gauss p L M E c hc e he he0 ha hd (han c)
    f hf i V hV haff X gen cor dense
  refine ⟨e,he,he0,ha,hd,han c,B,r/2,hB,half_pos hr,?_⟩
  intro T N hN hp ht hi
  obtain ⟨hm,hg⟩ := h T N hN hp ht hi
  refine ⟨fun z hz => hm z (hz.trans (half_le_self hr.le)), fun j => ?_⟩
  obtain ⟨b,hb,hval⟩ := hg j
  refine ⟨b,fun m => ?_,fun z hz => hval z (hz.trans (half_le_self hr.le))⟩
  rw [show r / 2 = r * (1 / 2) by ring, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb m) (by positivity)

end Q484.AddGauss
#print axioms Q484.AddGauss.translated_gauss
