import Q484.JointCrystal.CurveBoxDomain
import Q484.FourierCut.MarkedCount

open Filter Q484.FourierCut Q484.Scales Q484.Tubes
open scoped Topology
namespace Q484.JointCrystal
set_option maxHeartbeats 1800000

theorem curveBoxAnalyticDomain {d p k : ℕ} {m D : ℕ → ℕ}
    (h : PaperScale m D) (hk : 0 < k) (hd : 0 < d)
    (f : Fin p → (Fin d → ℝ) → ℝ) (hne : ∀ j, ∃ x, f j x ≠ 0)
    (hloc : ∀ j x, ∃ (u : (Fin d → ℝ) → ℝ) (g : (Fin d → ℂ) → ℂ),
      ContDiffAt ℝ 1 u x ∧ 0 < u x ∧ AnalyticAt ℂ g (complexify x) ∧
      ∀ᶠ y in 𝓝 x, f j y = u y * ‖g (complexify y)‖) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ i in atTop,
      let x := smoothR (m i)
      let N := m i ^ k
      let η := 8 * (x ^ b)⁻¹
      let Ω := siteDomain η (fun j => {y | f j y < η})
      0 < N ∧ 0 < η ∧ η ≤ 1 ∧ (x^((b:ℝ)+1))⁻¹ ≤ η ∧
      (∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η) ∧
      (∀ y ∈ Ω, ∀ j, η ≤ f j y) ∧
      ∀ [NeZero N], ∃ bad : Finset (Fin d → ZMod N),
        bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin d → ZMod N) ∧
        ∀ y ∉ bad, 3 * η ≤ Metric.infDist (gridPoint (torsionEquiv d N y)) Ωᶜ := by
  classical
  apply curveBoxDomain h hk hd f
  intro j
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨c,C,hc,hC,hh⟩ := marked_count (f j) (hne j) (hloc j) 41 (by norm_num)
    apply rows_siteTube_count (f j)
    refine ⟨c,C,hc,hC,?_⟩
    intro N R η hN hR he hm a ha H _ grid
    apply hh N R η hN hR he hm H grid
    intro z hz
    obtain ⟨y,r,_,hy,hy'⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨y,hy,by simpa only [smul_zero,add_zero] using hy'⟩

end Q484.JointCrystal

