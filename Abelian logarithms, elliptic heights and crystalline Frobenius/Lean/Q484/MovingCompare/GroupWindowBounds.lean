import Q484.MovingCompare.GroupWordBounds
namespace Q484.MovingCompare

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000 in
theorem group_window_bounds (T c u dim len B m C : ℕ) (aMax Hbudget R : ℝ)
    (hm : 1 ≤ m) (hr : 4 ≤ R) (ht : (T:ℝ) ≤ 4*R^62) (hc : (c:ℝ) ≤ R)
    (hu : (u:ℝ) ≤ R) (hl : (len:ℝ) ≤ R) (hd : dim ≤ 2^u)
    (ha : 0 ≤ aMax) (ha' : aMax ≤ m*R^(C+101))
    (hb : (B:ℝ) ≤ m*R^(C+101)) (hh : Hbudget ≤ m*R^(C+101)) :
    let extra := ((c + T*c + (T*c+1) : ℕ) : ℝ)
    let W := (m:ℝ)*R^(C+130)
    0 ≤ extra ∧
    1 + c * (((T:ℝ)+1)^c * (((T:ℝ)+1)^c + 1)) ≤ (2:ℝ)^extra ∧
    ((dim:ℝ) * ((2:ℝ)^aMax + c * (((T:ℝ)+1)^c * ((2:ℝ)^aMax * ((T:ℝ)+1)^c + 1))) + 1)^len ≤ (2:ℝ)^W ∧
    (len:ℝ) * ((B + Hbudget + Real.log ((T.factorial:ℝ)^c) / Real.log 2 + extra) *
      Real.log 2) ≤ W * Real.log 2 := by
  intro extra W
  have h₁ : 1 ≤ R := by linarith
  have h₀ := zero_le_one.trans h₁
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hT : (T:ℝ) ≤ R^63 :=
    ht.trans (by rw [show 63 = 62+1 by decide, pow_succ]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (pow_nonneg h₀ 62))
  have ht₁ : (T:ℝ)*c ≤ R^64 := by
    rw [show 64 = 63+1 by decide,pow_succ]
    exact mul_le_mul hT hc (by positivity) (by positivity)
  have ht₂ : ((T*T*c:ℕ):ℝ) ≤ R^127 := by
    push_cast
    rw [mul_assoc,show 127 = 63+64 by decide,pow_add]
    exact mul_le_mul hT ht₁ (by positivity) (by positivity)
  have he : extra ≤ R^65 := by
    unfold extra
    push_cast
    rw [show 65 = 64+1 by decide,pow_succ]
    have hle := le_self_pow₀ h₁ (by decide : (64:ℕ) ≠ 0)
    linarith only [ht₁,hc,h₁,hle,mul_le_mul_of_nonneg_left hr (pow_nonneg h₀ 64)]
  let M := (m:ℝ) * R^(C+128)
  have hp : 0 ≤ M := by unfold M; positivity
  have leM (j : ℕ) (hj : j ≤ C+128) : R^j ≤ M :=
    (pow_le_pow_right₀ h₁ hj).trans (le_mul_of_one_le_left (by positivity) hm')
  have hM : (m:ℝ)*R^(C+101) ≤ M :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by omega)) (by positivity)
  have sum (x : ℝ) (hx : x ≤ 4*M) : (len:ℝ)*x ≤ W := by
    calc
      _ ≤ R*(R*M) := (mul_le_mul_of_nonneg_left (hx.trans
        (mul_le_mul_of_nonneg_right hr hp)) (Nat.cast_nonneg len)).trans
          (mul_le_mul_of_nonneg_right hl (by positivity))
      _ = W := by
        unfold W M
        rw [show C+130 = C+128+2 by omega, pow_add R (C+128) 2]
        ring
  have hu' : (u:ℝ) ≤ M := hu.trans (by simpa using leM 1 (by omega))
  have h1 : 1 ≤ M := by simpa using leM 0 (by omega)
  have he' := he.trans (leM 65 (by omega))
  have hx : 0 ≤ extra := by unfold extra; positivity
  refine ⟨hx,group_extra T c,group_word_bounds T c u dim len B aMax extra Hbudget W ha hx
    (group_extra T c) hd (sum _ ?_) (sum _ ?_)⟩
  · linarith only [hu',h1,he',ha',hM]
  · linarith only [hb,hh,hM,he',ht₂.trans (leM 127 (by omega))]

end Q484.MovingCompare
