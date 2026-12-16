import Q484.Signed.KummerLayerVanish
import Q484.Signed.KummerLayerModel
import Q484.Signed.KummerActual

namespace Q484.Signed

variable (p : ℕ) {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]
  (tower : ℕ → Subgroup D) (L : Type*) [AddCommGroup L] [DistribMulAction D L]
  [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
  (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))

include hc in
theorem kummerLayerExactAtInfinity (n : ℕ) (c : kummerLayerZ p tower L n)
    (y : galoisPrimary p L)
    (trivial : ∀ g : tower n, (g : D) ∈ (⨅ i, tower i) → c.val g = (g : D) • y.val - y.val) :
    tateInc (kummerLayerUp p tower L hd) n (QuotientAddGroup.mk c) = 0 := by
  let d : tower n → L := fun g => c.val g - ((g : D) • y.val - y.val)
  have cont : Continuous d :=
    c.property.2.2.sub ((continuous_subtype_val.smul continuous_const).sub continuous_const)
  obtain ⟨m,hn,hm⟩ := kummerLayerVanish tower hd hc n d cont
    (fun g h => sub_eq_zero.mpr (trivial g h))
  obtain ⟨k,hk⟩ := y.property
  let r := max m k
  have hr : n ≤ r := hn.trans (le_max_left _ _)
  have kill : p^r • y.val = 0 := by
    obtain ⟨a,ha⟩ := pow_dvd_pow p (show k ≤ r from le_max_right _ _)
    rw [ha,mul_comm,mul_smul,hk,smul_zero]
  rw [← tateInc_coherent (kummerLayerUp p tower L hd) n r hr]
  have vanish : kummerLayerUp p tower L hd n r hr (QuotientAddGroup.mk c) = 0 := by
    change (QuotientAddGroup.mk (kummerLayerIncl p tower L hd n r hr c) :
      kummerLayer p tower L r) = 0
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨y.val,kill,fun g => ?_⟩
    exact sub_eq_zero.mp (hm ⟨g.val,hd (le_max_left m k) g.property⟩)
  rw [vanish,map_zero]

end Q484.Signed
