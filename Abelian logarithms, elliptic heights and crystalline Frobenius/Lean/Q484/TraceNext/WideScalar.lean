import Q484.TraceNext.InstallScalar

namespace Q484.TraceNext
open Q484.Scales Q484.TraceFull Filter Asymptotics

variable {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))

include hm hd hr hl

theorem wideBound {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      (m:ℝ) ≤ m*D i^(4*a) ∧ (m:ℝ)*D i^(2*a)*R^C ≤ m*D i^(4*a) := by
  filter_upwards [hd.eventually (eventually_ge_atTop 1),
    (hr.const_mul_left C).def (show 0 < 2*a by positivity)] with i hD ht
  intro m R
  have hD' : 0 < D i := zero_lt_one.trans_le hD
  have hR : 0 < R := smoothR_pos m
  have hpow : R^C ≤ D i^(2*a) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hR, Real.log_rpow hD']
    change ‖C * Real.log R‖ ≤ 2*a * ‖Real.log (D i)‖ at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hD)] at ht
    exact (le_abs_self _).trans ht
  refine ⟨le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow hD (by positivity)), ?_⟩
  calc
    _ ≤ (m:ℝ)*D i^(2*a)*D i^(2*a) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hD', show 2*a+2*a = 4*a by ring]

theorem wideScalar {a z E : ℝ} (ha : 0 < a) (hz : 0 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ i in atTop,
      let m := M i
      let R := smoothR m
      ∀ Q Pwide : ℝ, (m : ℝ) ≤ Q → Q ≤ (m : ℝ)*D i^(2*a) → Pwide = (m:ℝ)*D i^(4*a) →
        Pwide ≤ precision (4*a) m ⌊D i⌋₊ ∧
        2 ≤ (2 : ℝ)^(m^8) ∧
        (2 : ℝ)^(Q*R^E) ≤ (2 : ℝ)^(m^8) ∧
        3*R ≤ (2 : ℝ)^(m^8) ∧
        (2 : ℝ)^(Pwide*(2*R)^(2*(z+1)+1)) ≤ (2 : ℝ)^(m^10) ∧
        (2*R)^z ≤ (m : ℝ) := by
  filter_upwards [installScalar hm hd hr hl ha hz hE,
    installScalar hm hd hr hl (a := 2*a) (by positivity) hz hE,
    wideBound hm hd hr hl ha 0] with i h₁ h₂ hw
  intro m R Q Pwide hq hQ hP
  obtain ⟨_,ht,hb,hr',_,hz'⟩ := h₁ Q Q hq hQ le_rfl
  have hlow : (m:ℝ) ≤ Pwide := hw.1.trans_eq hP.symm
  have hu : Pwide ≤ (m:ℝ)*D i^(2*(2*a)) := by rw [show 2*(2*a) = 4*a by ring, hP]
  obtain ⟨hp,_,_,_,hw',_⟩ := h₂ Pwide Pwide hlow hu le_rfl
  rw [show 2*(2*a) = 4*a by ring] at hp
  exact ⟨hp,ht,hb,hr',hw',hz'⟩

end Q484.TraceNext
