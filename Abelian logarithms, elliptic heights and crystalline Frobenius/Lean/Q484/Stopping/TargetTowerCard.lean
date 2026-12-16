import Q484.Stopping.TargetCardExp
import Q484.Stopping.TargetCardNat
import Q484.Stopping.TargetCardPower
import Q484.Stopping.TargetBoxCard
import Q484.Upper.TargetJetSize
import Q484.Upper.NodeSelections
import Q484.Tensor.CapacityLimits

namespace Q484.Stopping
open Q484.Compression Q484.Smooth Q484.Scales Q484.Upper Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096

theorem target_tower_card {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 2 ≤ k)
    (d : ℕ) :
    ∀ᶠ i in atTop,
    let β := Fin ⌈X (m i)^3⌉₊
    let R := Fin k × β
    let S := allSelections (Fin k) (β × Fin d)
    let P := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P (Fin k → β)
    let N := m i ^ k
    let J := m i * ⌈smoothR (m i)⌉₊^(k+65)
    ∀ [NeZero N] (G : Type) [Fintype G], Fintype.card G ≤ N^d →
      ∀ (L : (↥S → ZMod N) → Prop) [Fintype (Subtype L)],
      (Fintype.card (Subtype L × ((RetainedBox full (m i) (jetOrder (m i)) × (R → G)) ×
        (R → JetIndex d J))) : ℝ) ≤ (2:ℝ)^((auxU k (m i):ℝ)/2) := by
  have ht : Tendsto (fun i => Real.log (m i : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp scale.m_top)
  filter_upwards [target_card_exp scale hk, scale.m_top.eventually (targetJetSize k d),
    capacity_limits scale (by norm_num : (0:ℝ)<1),scale.m_top.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop ((10+k+2*d+1)*Real.log 2))] with i he hj hlim hm hx
  intro β R S P full N J nz G _ hg L _
  have hh : 10+k+2*d+1 ≤ X (m i) :=
    (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hx
  have hS : Fintype.card ↥S ≤ (⌈X (m i)^3⌉₊*d+1)^k := by
    simpa only [Fintype.card_prod,Fintype.card_fin,β,S] using
      selectionCardBound (Fin k) (β × Fin d)
  have hp : Fintype.card P ≤ Fintype.card ↥S :=
    Fintype.card_le_of_injective (Subtype.val : P → ↥S) Subtype.val_injective
  have hσ : Fintype.card (P ⊕ (Fin k → β)) ≤ Fintype.card ↥S + ⌈X (m i)^3⌉₊^k := by
    simp only [Fintype.card_sum,Fintype.card_fun,β,Fintype.card_fin]
    exact Nat.add_le_add_right hp _
  have hl : Fintype.card (Subtype L) ≤ (m i^k)^Fintype.card ↥S := by
    have h := Fintype.card_le_of_injective (Subtype.val : Subtype L → (↥S → ZMod N))
      Subtype.val_injective
    rwa [Fintype.card_fun,ZMod.card] at h
  have ha := target_box_card full hm (Nat.le_of_succ_le hlim.2.2.2.1)
  have h := target_card_nat (Subtype L) (RetainedBox full (m i) (jetOrder (m i))) R G (J:=J) (d:=d) hm hl ha hg hj.1
  refine (Nat.cast_le.mpr h).trans (he _ ?_)
  simp only [R, β, Fintype.card_prod, Fintype.card_fin]
  exact target_card_power hk (by linarith) (by linarith) (by linarith) hS hσ

end Q484.Stopping

