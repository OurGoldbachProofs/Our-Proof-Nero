import Q484.Tensor.ProbeRescale
import Q484.Tensor.ProbeExtension

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical

/-- The metric and tensor values pulled back along one nonexpansive image. -/
structure ProbeImage where
  cost : ProbeGlobalCost
  metric : (ℝ × ℝ) → (ℝ × ℝ) → ℝ
  nonneg : ∀ p q, 0 ≤ metric p q
  self : ∀ p, metric p p = 0
  short : ∀ p q, metric p q ≤ cartesianLength p q
  move : ProbeMovementLaw cost

def ProbeImage.tile (C : ProbeImage) {r R : ℕ} (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (o : Fin r → Fin R) (hR : 0 < R) : ProbeImage where
  cost := probeLocalCost C.cost R (probeShift x origin o)
  metric := probeLocalDistance x origin o C.metric id
  nonneg _ _ := mul_nonneg (Nat.cast_nonneg _) (C.nonneg _ _)
  self p := by simp only [probeLocalDistance, C.self, mul_zero]
  short := probeLocalShort x origin o C.metric id hR C.short
  move := by
    intro Y _ p q D _ U hU
    let f := fun y => probeShift x origin o + (R : ℝ)⁻¹ • p y
    let g := fun y => probeShift x origin o + (R : ℝ)⁻¹ • q y
    have h := mul_le_mul_of_nonneg_left (C.move Y f g D U hU) (Nat.cast_nonneg R)
    rw [mul_add, Finset.mul_sum] at h
    refine h.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_))
    dsimp only [f,g]
    rw [probeTranslateLength, ← mul_assoc, mul_div_cancel₀ _ (show (R : ℝ) ≠ 0 by positivity)]

theorem ProbeImage.tile_normal {r R : ℕ} (C : ProbeImage) (x : Fin r → ℝ × ℝ)
    (origin : ℝ × ℝ) (hR : 0 < R)
    (I : Set (Fin r)) [Fintype ↥I]
    (normalize : ∀ o : Fin r → Fin R, ∃ Q t, ProbeNormal (C.tile x origin o hR).cost x Q t)
    (restrict : ∀ o : Fin r → Fin R, ∃ Q t, ProbeNormal (C.tile x origin o hR).cost
      (fun i : ↥I => x i.val) Q t) :
    ∃ (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)
      (Q₀ : (Fin r → Fin R) → OrdinarySystem ↥I) (t₀ : (Fin r → Fin R) → ℝ),
      (∀ o, ProbeNormal (probeLocalCost C.cost R (probeShift x origin o)) x (Q o) (t o)) ∧
      (∀ o, ProbeNormal (probeLocalCost C.cost R (probeShift x origin o))
        (fun i : ↥I => x i.val) (Q₀ o) (t₀ o)) := by
  choose Q t h using normalize
  choose Q₀ t₀ h₀ using restrict
  exact ⟨Q,t,Q₀,t₀,h,h₀⟩

end
end Q484.Tensor
