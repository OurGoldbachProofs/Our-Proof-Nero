import Q484.FourierCut.GridBalls
import Q484.FourierCut.PoleScale
import Q484.Crystal.Columns

namespace Q484.JointCrystal
open Q484.Crystal Q484.FourierCut Q484.Scales Filter
noncomputable section
set_option maxHeartbeats 2500000

variable {d : ℕ} {σ τ υ I J : Type} {m D : ℕ → ℕ}

/-- Bounds on a chart away from its pole. The constants are fixed before choosing the scale. -/
def curveBoxPole (z : (Fin d → ℂ) → σ → ℂ) (f : (Fin d → ℝ) → ℝ) : Prop :=
  ∃ (B : ℝ) (r : ℕ), 1 ≤ B ∧ ∀ η : ℝ, 0 < η → η ≤ 1 →
    generatorBalls z (siteDomain η (fun _ : Fin 1 => {y | f y < η})) η
      (η / (2 * B)) (B * (η ^ r)⁻¹)

theorem curveBoxPole.scale (scale : PaperScale m D) (b : ℕ)
    {z : (Fin d → ℂ) → σ → ℂ} {f : (Fin d → ℝ) → ℝ} (hp : curveBoxPole z f)
    (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    ∀ (η : ℝ) (Ω : Set (Fin d → ℝ)), (x ^ b)⁻¹ ≤ η → η ≤ 1 →
      (∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η) → (∀ y ∈ Ω, η ≤ f y) →
      generatorBalls z Ω η (x^((b:ℝ)+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  obtain ⟨B,r,hB,hp⟩ := hp
  filter_upwards [pole_scale_bound scale hB (Nat.cast_nonneg (α := ℝ) b) r] with i hs
  intro x η Ω hη hle hbox hf y hy
  dsimp only at hs
  rw [Real.rpow_natCast] at hs
  have hx : 0 < x := smoothR_pos _
  have he : 0 < η := lt_of_lt_of_le (by positivity) hη
  have hr : (x^((b:ℝ)+1))⁻¹ ≤ η / (2 * B) :=
    hs.2.1.trans (div_le_div_of_nonneg_right hη (by linarith))
  have hw : B * (η ^ r)⁻¹ ≤ (2:ℝ)^⌈x^2⌉₊ := by
    refine le_trans ?_ hs.2.2
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact (inv_le_inv₀ (pow_pos he _) (by positivity)).mpr (pow_le_pow_left₀ (by positivity) hη _)
  have hn : (siteDomain η (fun _ : Fin 1 => {y | f y < η}))ᶜ.Nonempty := by
    exact ⟨0, fun h0 => he.not_ge (h0.1 ⟨0,hd⟩).1⟩
  have hm : η < Metric.infDist y (siteDomain η (fun _ : Fin 1 => {y | f y < η}))ᶜ := by
    apply hy.trans_le
    apply (Metric.le_infDist hn).mpr
    intro u hu
    apply Metric.infDist_le_dist_of_mem
    exact fun h => hu ⟨hbox u h, fun _ => (hf u h).not_gt⟩
  obtain ⟨ha,hu⟩ := hp η he hle y hm
  exact ⟨fun l => (ha l).mono (Metric.closedBall_subset_closedBall hr),
    fun w hw' l => (hu w (Metric.closedBall_subset_closedBall hr hw') l).trans hw⟩

def curveBoxGenerators (h : Fin d ≃ Col I J)
    (moving : Fin 2 → (Fin d → ℂ) → σ → ℂ)
    (fixed : Fin 2 → (Fin d → ℂ) → τ → ℂ)
    (marked : (Fin d → ℂ) → υ → ℂ) (y : Fin d → ℂ) :
    Unit ⊕ (Fin 2 × σ) ⊕ (Fin 2 × τ) ⊕ υ → ℂ :=
  Sum.elim (fun _ => y (h.symm .scalar))
    (Sum.elim (fun j => moving j.1 y j.2)
      (Sum.elim (fun j => fixed j.1 y j.2) (marked y)))

theorem curveBoxBalls (scale : PaperScale m D) (b : ℕ) (h : Fin d ≃ Col I J)
    {moving : Fin 2 → (Fin d → ℂ) → σ → ℂ}
    {fixed : Fin 2 → (Fin d → ℂ) → τ → ℂ}
    {marked : (Fin d → ℂ) → υ → ℂ}
    {f g : Fin 2 → (Fin d → ℝ) → ℝ} {p : (Fin d → ℝ) → ℝ}
    (hm : ∀ a, curveBoxPole (moving a) (f a))
    (hf : ∀ a, curveBoxPole (fixed a) (g a))
    (hp : curveBoxPole marked p) :
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    ∀ (η : ℝ) (Ω : Set (Fin d → ℝ)), (x ^ b)⁻¹ ≤ η → η ≤ 1 →
      (∀ y ∈ Ω, ∀ j, η ≤ y j ∧ y j ≤ 1 - η) →
      (∀ y ∈ Ω, ∀ a, η ≤ f a y) → (∀ y ∈ Ω, ∀ a, η ≤ g a y) →
      (∀ y ∈ Ω, η ≤ p y) →
      (x^((b:ℝ)+1))⁻¹ ≤ η ∧
      generatorBalls (curveBoxGenerators h moving fixed marked) Ω η
        (x^((b:ℝ)+1))⁻¹ ((2:ℝ)^⌈x^2⌉₊) := by
  have hd := (h.symm .scalar).isLt
  have hd' : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  filter_upwards [eventually_all.mpr (fun a => (hm a).scale scale b hd'),
    eventually_all.mpr (fun a => (hf a).scale scale b hd'), hp.scale scale b hd',
    pole_scale_bound scale (le_refl (1:ℝ)) (Nat.cast_nonneg (α := ℝ) b) 0]
    with i h₁ h₂ h₃ hs
  intro x η Ω hη hle hbox hfm hfg hfp
  dsimp only at hs
  rw [Real.rpow_natCast] at hs
  have hr : (x^((b:ℝ)+1))⁻¹ ≤ η := hs.1.trans hη
  have hx : 0 < x := smoothR_pos _
  have he : 0 < η := lt_of_lt_of_le (by positivity) hη
  refine ⟨hr,?_⟩
  intro y hy
  have ha (a) := h₁ a η Ω hη hle hbox (fun u hu => hfm u hu a) y hy
  have hb (a) := h₂ a η Ω hη hle hbox (fun u hu => hfg u hu a) y hy
  have hc := h₃ η Ω hη hle hbox hfp y hy
  constructor
  · rintro (_ | (j | (j | j)))
    · intro u _
      let proj : (Fin d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (h.symm .scalar)
      exact proj.analyticAt u
    · exact (ha j.1).1 j.2
    · exact (hb j.1).1 j.2
    · exact hc.1 j
  · intro u hu
    rintro (_ | (j | (j | j)))
    · have hy' : y ∈ Ω := by
        by_contra hn
        exact he.not_ge (hy.le.trans (Metric.infDist_zero_of_mem (show y ∈ Ωᶜ from hn)).le)
      let l := h.symm .scalar
      have hdist : dist (u l) (y l : ℂ) ≤ (x^((b:ℝ)+1))⁻¹ :=
        (dist_pi_le_iff (by positivity : 0 ≤ (x^((b:ℝ)+1))⁻¹)).mp (Metric.mem_closedBall.mp hu) l
      have ht := norm_sub_norm_le (u l) (y l : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (he.le.trans (hbox y hy' l).1)] at ht
      rw [dist_eq_norm] at hdist
      change ‖u l‖ ≤ _
      exact le_trans (by linarith only [ht, hdist, hr, (hbox y hy' l).2] : ‖u l‖ ≤ 1)
        (one_le_pow₀ (by norm_num))
    · exact (ha j.1).2 u hu j.2
    · exact (hb j.1).2 u hu j.2
    · exact hc.2 u hu j

end
end Q484.JointCrystal

