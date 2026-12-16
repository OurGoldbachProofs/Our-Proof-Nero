import Q484.Main.ExponentialDisk
import Q484.Main.ReceivingTranslation
import Q484.AddBounds.Standard

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Q484.Division Q484.Readout Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
attribute [local instance] AbelianVariety.ambientTopology VectorExtension.ambientTopology

variable {I K L : Type} [Field K] [Fintype I] {A : AbelianVariety K}
    [NontriviallyNormedField L] [Algebra K L] (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] {d : ℕ}

def separatedAt (i : I) (c : ℝ) (Y : E.ambientPoints L) : Prop :=
  inChart ((projectAmbient E L Y).toMul.left ≫ f) i ∧
    ∀ z, Normalized ((projectAmbient E L Y).toMul.left ≫ f) z → c ≤ ‖z i‖

/-- The constant is chosen before the denominator, row, lift, and prolongation.
The only Diophantine separation input is Corpet's model inequality. -/
theorem uniform_receiving_disk [NumberField K] (cor : corpetModel)
    (dense : Dense {z : L | IsAlgebraic ℚ_[p] z}) (hf : f ≫ projection I K = A.variety.hom)
    (i : I) (exp : (Fin d → L) → E.ambientPoints L) (he : ContinuousAt exp 0)
    (h0 : exp 0 = 0) :
    ∃ c r : ℝ, 0 < c ∧ 0 < r ∧ ∀ (v : Fin d → L), ‖v‖ ≤ r →
      ∀ (N : ℕ), 0 < N → ¬ p ∣ N → ∀ (T : E.ambientPoints L), N • T = 0 →
      inChart ((projectAmbient E L T).toMul.left ≫ f) i →
      separatedAt E f i c T ∧ ∀ j : ℕ,
        separatedAt E f i c (T + exp (((j : L) / (N : L)) • v)) := by
  have := (local_norm p L).1
  obtain ⟨c,r,hc,hr,h⟩ := exp_disk E f p cor dense (numberLocal p K L) hf
    (Q484.AddBounds.translation_cross L f hf) i exp he h0
  refine ⟨c,r,hc,hr,?_⟩
  intro v hv N hN hprime T ht hi
  constructor
  · have hz := h 0 (by simpa using hr.le) T N hN ht hi
    rw [h0,add_zero] at hz
    exact hz
  intro j
  have hu : ‖(N : L)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) N, norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hprime)
  have hq : ‖(j : L) / (N : L)‖ ≤ 1 := by
    rw [norm_div,hu,div_one]
    exact (local_norm p L).2.2.2 j
  apply h _ _ T N hN ht hi
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hq).trans hv

theorem receiving_rows_separated {D : Type} [Field D] [Algebra K D] {N : ℕ}
    (i : I) (c : ℝ) (v : Fin d → L) (exp : (Fin d → L) → E.ambientPoints L)
    (good : ∀ (T : E.ambientPoints L), N • T = 0 →
      inChart ((projectAmbient E L T).toMul.left ≫ f) i →
      separatedAt E f i c T ∧ ∀ j : ℕ,
        separatedAt E f i c (T + exp (((j : L) / (N : L)) • v)))
    (σ : D →ₐ[K] L) (Q : E.ambientPoints D) (label : (Fin d → ZMod N) →+ E.ambientPoints D)
    (b : Fin d → ZMod N)
    (split : ∀ (j : ℕ) x, receivingPoints E σ (j • Q + label x) =
      receivingPoints E σ (label (x + j • b)) + exp (((j : L) / (N : L)) • v)) :
    ∀ (j : ℕ) x, inChart ((projectAmbient E L
      (receivingPoints E σ (label (x + j • b)))).toMul.left ≫ f) i →
      separatedAt E f i c (receivingPoints E σ (label (x + j • b))) ∧
      separatedAt E f i c (receivingPoints E σ (j • Q + label x)) := by
  intro j x hi
  have ht : N • receivingPoints E σ (label (x + j • b)) = 0 := by
    rw [← map_nsmul, kummer_label_torsion, map_zero]
  obtain ⟨hT,hY⟩ := good _ ht hi
  rw [split j x]
  exact ⟨hT,hY j⟩

end
end Q484.Main

