import Q484.AddGauss.Fixed
import Q484.AddGauss.Eval
import Q484.Main.SeparatedMark

open Q484.AddGauss Q484.Readout MvPolynomial
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Main Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem generator_mark (p : ℕ) [Fact p.Prime]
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
    ∃ c B r : ℝ, 0 < c ∧ 0 < B ∧ 0 < r ∧ ∀ W ∈ 𝓝 (0 : Fin n → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin n) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        e (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • e ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, e (((j : L) / (N : L)) • l P) = j • e ((N : L)⁻¹ • l P)) ∧
        (∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          separatedAt E f i c T ∧ ∀ j : ℕ,
            separatedAt E f i c (T + e (((j : L) / (N : L)) • l P))) ∧
        (∀ t : L, ‖t‖ ≤ 1 → ‖t • l P‖ < r) ∧
        ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          ∀ t : L, ‖t‖ ≤ 1 →
            ∃ hm : (T + e (t • l P)).toMul.left (⊥ : PrimeSpectrum L) ∈ V,
              ∀ j, ‖ambientEval V (T + e (t • l P)).toMul hm (X j)‖ ≤ B := by
  obtain ⟨B,r,hB,hr,H⟩ := fixed_gauss p L E a hc e he he0 ha hd han f hf i V hV haff X gen cor dense
  obtain ⟨c,hc',hchoose⟩ := separated_mark E f p cor dense hf i e he he0 l choose
  refine ⟨c,B,r,hc',hB,hr,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hz,hl,hsmall,hdiv,hsep⟩ :=
    hchoose (W ∩ Metric.ball 0 r) (inter_mem hW (Metric.ball_mem_nhds _ hr))
  have small (t : L) (ht : ‖t‖ ≤ 1) : ‖t • l P‖ < r := by
    simpa only [Metric.mem_ball,dist_zero_right] using (hsmall t ht).2
  refine ⟨P,g,hP,hg,hz,hl,fun t ht => (hsmall t ht).1,hdiv,hsep,small,?_⟩
  intro N hn hp T hT hi t ht
  have := (local_norm p L).1
  obtain ⟨hm,hseries⟩ := H T N hn hp hT hi
  refine ⟨hm _ (small t ht).le,fun j => ?_⟩
  obtain ⟨b,hb,heq⟩ := hseries j
  obtain ⟨hs,eq⟩ := heq _ (small t ht).le
  rw [eq]
  exact gauss_eval b hr hB.le hb _ (small t ht).le hs

end
end Q484.Main

