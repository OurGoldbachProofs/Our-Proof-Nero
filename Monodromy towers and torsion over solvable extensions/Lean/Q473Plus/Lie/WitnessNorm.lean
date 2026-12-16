import Q473Plus.Lie.Stratum

namespace Q473Plus.Lie.Greenberg

variable {K S X W : Type*} [NormedField K] [CommRing S]

theorem norm_of_dvd (i : S →+* K) (h : ∀ z, ‖i z‖ ≤ 1) {x y : S} (d : x ∣ y) :
    ‖i y‖ ≤ ‖i x‖ := by
  obtain ⟨a,rfl⟩ := d
  rw [map_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (h _)

theorem witness_norm (i : S →+* K) (h : ∀ z, ‖i z‖ ≤ 1)
    {π : S} (hπ : 0 < ‖i π‖) {x : X} {s : ℕ} {w : W}
    {detect residual split : X → ℕ → W → S}
    (hw : Witness π detect residual split x s w)
    {a b c : ℝ}
    (ha : ‖i (detect x s w)‖ = ‖i π‖^s * a)
    (hb : ‖i (residual x s w)‖ = (‖i π‖^s)^2 * b)
    (hc : ‖i (split x s w)‖ = (‖i π‖^s)^2 * c) :
    ‖i π‖^s ≤ a ∧ b ≤ (‖i π‖^s)^10 ∧ c ≤ (‖i π‖^s)^4 := by
  obtain ⟨hd,hr,hq⟩ := hw
  have hd' := norm_of_dvd i h hd
  have hr' := norm_of_dvd i h hr
  have hq' := norm_of_dvd i h hq
  rw [map_pow,norm_pow,ha,two_mul,pow_add] at hd'
  rw [map_pow,norm_pow,hb,show 12*s = s*2+s*10 by ring,pow_add,pow_mul,pow_mul] at hr'
  rw [map_pow,norm_pow,hc,show 6*s = s*2+s*4 by ring,pow_add,pow_mul,pow_mul] at hq'
  exact ⟨le_of_mul_le_mul_left hd' (by positivity),le_of_mul_le_mul_left hr' (by positivity),
    le_of_mul_le_mul_left hq' (by positivity)⟩

end Q473Plus.Lie.Greenberg
