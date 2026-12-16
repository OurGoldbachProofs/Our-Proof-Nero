import Q484.Main.Obstruction
import Q484.Main.ReceivingBound

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Filter Topology MvPolynomial
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
attribute [local instance] VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [NumberField K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}

/-- All extra smallness conditions enter through W. The bound c applies at
every level and to each prolongation, including the zero marking. -/
theorem separated_mark (cor : corpetModel)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0)
    (h0 : exp 0 = 0) (l : E.points →+ (Fin d → L))
    (choose : ∀ W ∈ 𝓝 (0 : Fin d → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        ∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, exp (((j : L) / (N : L)) • l P) = j • exp ((N : L)⁻¹ • l P)) :
    ∃ c : ℝ, 0 < c ∧ ∀ W ∈ 𝓝 (0 : Fin d → L),
      ∃ (P : E.points) (g : MvPolynomial (Fin d) ℚ),
        DenseRange (fun m : ℤ => pointSupport A.variety
          (m • E.project (fieldSource K) P).toMul) ∧
        g ≠ 0 ∧ aeval (l P) g = 0 ∧
        exp (l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
        (∀ t : L, ‖t‖ ≤ 1 → t • l P ∈ W) ∧
        (∀ N : ℕ, ¬ p ∣ N →
          N • exp ((N : L)⁻¹ • l P) = restrictPoints E.total (fieldPointArrow K L) P ∧
          ∀ j : ℕ, exp (((j : L) / (N : L)) • l P) = j • exp ((N : L)⁻¹ • l P)) ∧
        ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints L), N • T = 0 →
          inChart ((projectAmbient E L T).toMul.left ≫ f) i →
          separatedAt E f i c T ∧ ∀ j : ℕ,
            separatedAt E f i c (T + exp (((j : L) / (N : L)) • l P)) := by
  obtain ⟨c,r,hc,hr,hdisk⟩ := uniform_receiving_disk E f p cor dense hf i exp he h0
  refine ⟨c,hc,?_⟩
  intro W hW
  obtain ⟨P,g,hP,hg,hz,hl,hsmall,hdiv⟩ :=
    choose (W ∩ Metric.ball 0 r) (inter_mem hW (Metric.ball_mem_nhds _ hr))
  have hball := (hsmall 1 (by simp)).2
  rw [one_smul, Metric.mem_ball, dist_zero_right] at hball
  exact ⟨P,g,hP,hg,hz,hl,fun t ht => (hsmall t ht).1,hdiv,hdisk _ hball.le⟩

end
end Q484.Main

