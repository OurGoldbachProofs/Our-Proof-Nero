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

theorem fixed_gauss (p : ℕ) [Fact p.Prime]
    {K I : Type} [Field K] [NumberField K] [Fintype I]
    (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L] [IsAlgClosed L]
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
  obtain ⟨B,hB,hb⟩ := Q484.AddBounds.fixed_receiving E f hf i V hV X p L cor dense
  obtain ⟨r,hr,H⟩ := ambient_gauss p L E c hc e he he0 ha hd han V haff X gen B hB
  refine ⟨B,r,hB,hr,?_⟩
  intro T N hN hp ht hi
  obtain ⟨hT,hx⟩ := hb T N hN hp ht hi
  exact H T hT hx

end
end Q484.AddGauss
