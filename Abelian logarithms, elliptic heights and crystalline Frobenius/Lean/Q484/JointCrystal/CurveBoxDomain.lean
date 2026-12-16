import Q484.FourierCut.FamilyMap
import Q484.FourierCut.GridMargin
import Q484.FourierCut.TubeRows
import Q484.FourierCut.PoleScale
import Q484.FourierCut.Polynomial

open Filter Q484.FourierCut Q484.Scales
namespace Q484.JointCrystal
set_option maxHeartbeats 1200000

variable {d p k : ℕ} {m D : ℕ → ℕ}
    (h : PaperScale m D) (hk : 0 < k) (hd : 0 < d)
    (f : Fin p → (Fin d → ℝ) → ℝ)
    (hf : ∀ j, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | f j x < η}).card * W ^ 40 ≤ Fintype.card (Fin d → Fin N))

include h hk hd hf in
theorem curveBoxDomain :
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
  obtain ⟨c,T,hc,_,hh⟩ := finite_siteTube_count f hf
  filter_upwards [grid_margin h d p k hk c T hc] with b hb
  filter_upwards [hb,pole_scale_bound h (le_refl (1 : ℝ)) (Nat.cast_nonneg (α := ℝ) b) 0]
    with i hi hs
  intro x N η Ω
  obtain ⟨W,Z,hn,hw,ht,he,hm,hη,hle,_,hz,hcap,hscale⟩ := hi
  obtain ⟨hcard,hsep,hbox⟩ := site_geometry (fun j => {y | f j y < η}) hd hn hη hz hcap
    (R := ⌊x⌋₊) hscale (hh N W η hn hw ht he hm)
  have hx : 0 < smoothR (m i) := smoothR_pos _
  dsimp only at hs
  rw [Real.rpow_natCast] at hs
  have hmarg : (smoothR (m i) ^ b)⁻¹ ≤ η := le_mul_of_one_le_left (by positivity) (by norm_num)
  refine ⟨hn,hη,hle,hs.1.trans hmarg,hbox,
    fun y hy j => le_of_not_gt (hy.2 j),?_⟩
  intro inst
  let q := torsionEquiv d N
  refine ⟨(siteBad N Z η (fun j => {y | f j y < η})).map q.symm.toEmbedding,?_,?_⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    exact hcard
  intro y hy
  apply hsep
  intro hy'
  exact hy (Finset.mem_map.mpr ⟨q y,hy',q.symm_apply_apply y⟩)

end Q484.JointCrystal

