import Q484.Height.BernardiVal

namespace Q484.Height
open Filter Topology

variable (p : ℕ) [Fact p.Prime] {G : Type*}

theorem bernardi_pole_norm {x : ℚ} (hx : x ≠ 0)
    (small : ‖(x : ℚ_[p])⁻¹‖ < 1) : bernardiVal p x < 0 := by
  have hn : (x : ℚ_[p]) ≠ 0 := by exact_mod_cast hx
  rw [norm_inv, inv_lt_one₀ (norm_pos_iff.mpr hn)] at small
  rw [bernardiVal_eq p x hx, ← WithTop.coe_zero, WithTop.coe_lt_coe,
    ← Padic.valuation_ratCast (p := p), ← not_le, ← Padic.norm_le_one_iff_val_nonneg]
  exact not_le.mpr small

theorem bernardi_pole_near (l : Filter G) (x : G → ℚ) (u : G → ℚ_[p])
    (hu : Tendsto u l (𝓝 0)) (hx : ∀ᶠ A in l, x A ≠ 0)
    (he : ∀ᶠ A in l, u A = (x A : ℚ_[p])⁻¹) :
    ∀ᶠ A in l, bernardiVal p (x A) < 0 := by
  filter_upwards [hx, he, hu.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))]
    with A ha ea small
  exact bernardi_pole_norm p ha (ea ▸ (show ‖u A‖ < 1 from small))

theorem bernardi_pole_comap [Zero G] {T : Type*} [TopologicalSpace T] [Zero T]
    (t : G → T) (x : G → ℚ) (u : T → ℚ_[p])
    (hu : Tendsto u (𝓝 0) (𝓝 0))
    (hx : ∀ᶠ A in comap t (𝓝 0), A ≠ 0 → x A ≠ 0)
    (he : ∀ᶠ A in comap t (𝓝 0), A ≠ 0 → u (t A) = (x A : ℚ_[p])⁻¹) :
    ∀ᶠ A in comap t (𝓝 0), A ≠ 0 → bernardiVal p (x A) < 0 := by
  have ht : Tendsto (fun A => u (t A)) (comap t (𝓝 0)) (𝓝 0) :=
    hu.comp tendsto_comap
  filter_upwards [hx, he, ht.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))]
    with A ha ea small hn
  apply bernardi_pole_norm p (ha hn)
  rw [← ea hn]
  exact small

end Q484.Height
