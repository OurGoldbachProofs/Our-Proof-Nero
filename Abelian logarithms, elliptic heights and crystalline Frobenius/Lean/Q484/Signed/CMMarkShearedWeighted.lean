import Q484.Signed.CMMarkShearedReadout
import Q484.Signed.CMMarkWeightedFull
import Q484.Signed.CMMarkJetError

namespace Q484.Signed
open Q484.Crystal Q484.HeightGrid

variable {K F I T : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Field F] [NumberField F]
    [Fintype (Col I T)] [DecidableEq (Col I T)]
    {c : I → F} {φ : MvPolynomial (MarkParam I T) F →+* K}
    {R : MarkParam I T → ℝ} {base N factor cut d j : ℕ}

theorem cm_mark_sheared_weighted (i : T → I) (n : K) (l : I → Fin 2 → K)
    (g χ q : T → K) (S : Finset (Col I T → ℕ)) (J α β : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (A D : ℝ)
      (U M : Matrix ↥S ↥S K), 0 ≤ A → 1 ≤ D → (∀ t ∈ S, ∑ k, t k ≤ J) →
      CMMarkWeighted c φ R base N factor cut (fun t : ↥S => ∑ k, t.val k) d j A α β D M →
      CMJetError (fun t : ↥S => ∑ k, t.val k) A D ((1/2 : ℝ)^(cut+1)) U M →
      ∃ Z : Type, ∃ P : ↥S → ↥S → MarkSeries I T F Z,
        (∀ t y, (P t y).layerIntegral c base N factor cut (d+α*J) (j+β*J)) ∧
        (∀ t y h, h ≤ cut → ∀ a ∈ (P t y).terms h, ((P t y).jet h a).totalDegree ≤ d+α*J) ∧
        ∀ (u : ↥S) (y : ↥S), ‖U u y - cmShearedCut (fun h k => ∑ t ∈ S,
          (if ht : t ∈ S then φ ((P ⟨t,ht⟩ y).layer c h) else 0) *
            cmShearEntry (cmShearPolynomial i n l g χ q) t u.val k) J cut‖ ≤
          A * D^J * B^J * (1/2 : ℝ)^(cut+1-2*J) := by
  classical
  obtain ⟨B,hB,hread⟩ := cm_mark_sheared_readout (Y := ↥S) (c := c) (φ := φ) (R := R)
    (base := base) (N := N) (factor := factor) (cut := cut) (d := d+α*J) (j := j+β*J)
    i n l g χ q
  refine ⟨B,hB,?_⟩
  intro A D U M hA hD hS hM hU
  have hD₀ := zero_le_one.trans hD
  have hr : ∀ t : ↥S, ∑ k, t.val k ≤ J := fun t => hS t.val t.property
  obtain ⟨Z,P,hi,hd,he⟩ := hread S J _ M (by exact mul_nonneg hA (pow_nonneg hD₀ J))
    hS (hM.full hD hr)
  refine ⟨Z,P,hi,hd,?_⟩
  intro u y
  rw [← sub_add_sub_cancel (U u y) (M u y)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (he u y))
  refine (hU.error u y).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD
      ((Nat.sub_le _ _).trans (hr u))) hA).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hB))
  · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)

end Q484.Signed
