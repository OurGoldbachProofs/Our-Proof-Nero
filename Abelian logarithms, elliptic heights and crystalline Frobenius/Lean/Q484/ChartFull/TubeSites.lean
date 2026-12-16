import Q484.ChartFull.TubeScale
import Q484.FourierCut.GridPoles
import Q484.FourierCut.Subsite

namespace Q484.ChartFull
open Q484.FourierCut Q484.Readout Q484.Main Q484.Scales Filter

theorem paired_sites {n : ℕ}
    (F : Option (Fin n) → Fin 2 → (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℝ) → ℝ)
    (hF : ∀ a j, ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N W : ℕ) (η : ℝ), 0 < N → 1 ≤ (W : ℝ) →
      C ≤ W → 8 * η ≤ ((W : ℝ) ^ c)⁻¹ → 1 / (N : ℝ) ≤ 8 * η →
      (siteTube N η {x | F a j x < η}).card * W ^ 40 ≤
        Fintype.card (Fin (Fintype.card (Fin 1 × Letter (Fin n))) → Fin N))
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) (A : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ l in atTop,
      let N := m l ^ k
      let η := 8 * (smoothR (m l)^b)⁻¹
      0 < N ∧ 0 < η ∧ η ≤ 1 ∧ ∀ [NeZero N],
      ∃ bad : Finset (FullGrid (Fin n) N),
        bad.card * ⌊smoothR (m l)⌋₊ ^ A ≤ Fintype.card (FullGrid (Fin n) N) ∧
        ∀ x ∉ bad, ∀ a j,
          let v := Q484.FourierCut.gridPoint (flattenOne n N x)
          η < Metric.infDist v (siteDomain η (fun _ : Fin 1 => {y | F a j y < η}))ᶜ ∧
          η ≤ F a j v := by
  classical
  have hd : 0 < Fintype.card (Fin 1 × Letter (Fin n)) := by rw [flattenOne_dim]; omega
  obtain ⟨c,T,hc,_,geom⟩ := option_site_geometry F hd hF
  filter_upwards [grid_power_margin h (Fintype.card (Fin 1 × Letter (Fin n))) ((n+1)*2) k A hk c T hc] with b hb
  filter_upwards [hb] with l hl
  obtain ⟨W,Z,hn,hw,ht,he,hm,hη,hle,hz,hcap,hscale⟩ := hl
  intro N η
  refine ⟨hn,hη,hle,?_⟩
  intro inst
  obtain ⟨s,S,hcard,hsep,hbox,hf⟩ :=
    geom N W η hn hw ht he hm Z _ η hη hz hcap hscale
  let q := flattenOne n N
  refine ⟨s.map q.symm.toEmbedding,?_,?_⟩
  · rw [Finset.card_map, Fintype.card_congr q]
    by_cases ha : A = 0
    · rw [ha, pow_zero, mul_one]
      exact Finset.card_le_univ _
    by_cases hr : 1 ≤ ⌊smoothR (m l)⌋₊
    · refine (Nat.mul_le_mul_left _ ?_).trans hcard
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr (by omega)
    · have hz' : ⌊smoothR (m l)⌋₊ = 0 := by omega
      rw [hz',zero_pow ha, mul_zero]
      exact Nat.zero_le _
  intro x hx a j
  have haway : q x ∉ s := fun hq => hx (Finset.mem_map.mpr ⟨q x,hq,q.symm_apply_apply x⟩)
  exact subsite hd hη hη (hsep _ haway) hbox (F a j) (fun y hy => hf y hy a j)

end Q484.ChartFull


