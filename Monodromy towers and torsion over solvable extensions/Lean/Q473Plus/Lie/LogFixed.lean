import Q473Plus.Lie.PowerFixed
import Q473Plus.Exact.LogLimit
namespace Q473Plus.Lie
open Matrix NormedSpace Filter Topology
variable {p d : ℕ} [hp : Fact p.Prime]

theorem log_fixed {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    (ι : Mat d p →+* A)
    (v : Fin d → ℤ_[p]) (j : Fin d) (rowMap : A →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ a, rowMap (ι a) = ((a *ᵥ v) j : ℚ_[p]))
    (x : A) (small : x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (g : Mat d p) (eg : exp x = ι g)
    (cong : ∃ X, g - 1 = (p : ℤ_[p]) • X)
    (k : ℕ) (fixed : ∃ w, g *ᵥ v - v = (p : ℤ_[p])^k • w)
    (z : ℤ_[p]) (hz : rowMap x = (z : ℚ_[p])) : (p : ℤ_[p])^k ∣ z := by
  have lim := (rowMap.continuous.tendsto x).comp (Q473Plus.Exact.padicLogLimit small)
  have h : ‖rowMap x‖ ≤ ‖(p : ℚ_[p])^k‖ := by
    apply le_of_tendsto lim.norm
    apply Eventually.of_forall
    intro n
    obtain ⟨w,hw⟩ := power_fixed g cong v k fixed n
    simp only [Function.comp_apply,eg,← map_pow ι,← map_one ι,← map_sub ι,map_smul,
      coord,hw,Pi.smul_apply,smul_eq_mul,PadicInt.coe_mul,PadicInt.coe_pow,
      PadicInt.coe_natCast]
    have hne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [pow_add, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero n hne),norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (w j).property
  rw [hz] at h
  have hk : (p : ℚ_[p])^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨⟨(z : ℚ_[p]) / (p : ℚ_[p])^k, ?_⟩, ?_⟩
  · change ‖(z : ℚ_[p]) / (p : ℚ_[p])^k‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hk)).mpr h
  · apply Subtype.ext
    change (z : ℚ_[p]) = ((↑((p : ℤ_[p])^k) : ℚ_[p]) * ((z : ℚ_[p]) / (p : ℚ_[p])^k))
    rw [PadicInt.coe_pow,PadicInt.coe_natCast,mul_div_cancel₀ _ hk]
end Q473Plus.Lie
