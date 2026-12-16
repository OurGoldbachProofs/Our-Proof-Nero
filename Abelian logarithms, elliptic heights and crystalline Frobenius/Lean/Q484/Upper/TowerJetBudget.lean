import Q484.Upper.TargetJetOrder
import Q484.Upper.TargetJetSize

namespace Q484.Upper
open Q484.Compression Q484.Scales Filter
open scoped Classical
set_option maxHeartbeats 1500000

theorem towerJetBudget {m D : ℕ → ℕ} (h : PaperScale m D) {k d : ℕ}
    (hk : 0 < k) (_hd : 0 < d) :
    ∀ᶠ i in atTop,
      let β := Fin ⌈X (m i)^3⌉₊
      let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
      let F₁ := collapsedFull P₁ (Fin k → β)
      let R := ⌈smoothR (m i)⌉₊
      let J := jetOrder (m i)
      let J₀ := m i * R ^ (k + 65)
      0 < J₀ ∧ 2 ≤ R ∧ 0 < J ∧ 0 < (F₁ᶜ).card ∧
      R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card (Fin k) * m i)) ≤ J ∧
      4*R^3*Fintype.card (Fin k × β)*d*(J+F₁.card*(m i-1)) ≤ J₀ := by
  filter_upwards [targetJetOrder h k d, h.m_top.eventually (targetJetSize k d),
    h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with i horder hsize hm hr
  intro β P₁ F₁ R J J₀
  have hR : 2 ≤ R := by
    have hreal : (2:ℝ) ≤ R := le_trans (show 2 ≤ smoothR (m i) from hr) (Nat.le_ceil _)
    exact_mod_cast hreal
  have hR' : 0 < R := by omega
  have hj : 0 < J := Nat.ceil_pos.mpr
    (mul_pos (Nat.cast_pos.mpr hm) (pow_pos (smoothR_pos (m i)) 40))
  refine ⟨Nat.mul_pos hm (pow_pos hR' _), hR, hj, ?_, horder, hsize.2 P₁⟩
  have he : (F₁ᶜ).card = Fintype.card P₁ := by
    simp only [F₁, Finset.card_compl, Fintype.card_sum, collapsedFull,
      Finset.card_map, Finset.card_univ, Nat.add_sub_cancel]
  rw [he]
  let q : ↥(allSelections (Fin k) (β × Fin d)) :=
    ⟨∅, (mem_allSelections _).mpr (by simp [validSelection])⟩
  refine Fintype.card_pos_iff.mpr ⟨⟨q, Finset.mem_compl.mpr ?_⟩⟩
  intro hq
  obtain ⟨b,hb⟩ := ((mem_fullSelections_iff _).mp
    ((mem_fullSelectionIndices _).mp hq)).2 ⟨0,hk⟩
  exact Finset.notMem_empty _ hb

end Q484.Upper
