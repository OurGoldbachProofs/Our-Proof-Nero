import Mathlib

namespace Q484.Crystal

/-- Clearing the only two denominators before applying the coefficient map. -/
theorem trace_slope_image {A S : Type*} [CommRing A] [CommRing S] (i : A →+* S)
    (x y d a₁ a₃ b₂ : A) (Y b X : S)
    (hY : Y = 2 * i y + i a₁ * i x + i a₃)
    (hb : 2 * b = 2 * i d + i a₁) (hX : 12 * X = 12 * i x + i b₂) :
    Y ∈ Set.range i ∧ 2 * b ∈ Set.range i ∧ 12 * X ∈ Set.range i := by
  refine ⟨⟨2*y+a₁*x+a₃,?_⟩,⟨2*d+a₁,?_⟩,⟨12*x+b₂,?_⟩⟩
  · rw [hY,map_add,map_add,map_mul,map_mul,map_ofNat]
  · rw [hb,map_add,map_mul,map_ofNat]
  · rw [hX,map_add,map_mul,map_ofNat]

variable {R K : Type*} [CommRing R] [NormedField K] [CharZero K]

theorem trace_slope_scaled_coeff (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1)
    (c : ℕ) (hc : c ≠ 0) (f : PowerSeries K)
    (h : (c : PowerSeries K) * f ∈ Set.range (PowerSeries.map i)) (n : ℕ) :
    ‖f.coeff n‖ ≤ ‖(c : K)⁻¹‖ := by
  obtain ⟨g,hg⟩ := h
  have he := congrArg (PowerSeries.coeff n) hg
  rw [PowerSeries.coeff_map,PowerSeries.coeff_natCast_mul] at he
  have hne : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc
  calc
    ‖f.coeff n‖ = ‖(c : K)⁻¹ * i (g.coeff n)‖ := by rw [he,inv_mul_cancel_left₀ hne]
    _ ≤ ‖(c : K)⁻¹‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hi _)

/-- Uniform in the label and the torsion order. The norm bounds retain
the denominators at residue characteristics two and three. -/
theorem trace_slope_bound (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1)
    (x y d a₁ a₃ b₂ : PowerSeries R) (Y b X : PowerSeries K)
    (hY : Y = 2*y.map i + a₁.map i*x.map i + a₃.map i)
    (hb : 2*b = 2*d.map i + a₁.map i) (hX : 12*X = 12*x.map i + b₂.map i) :
    ∀ n : ℕ, ‖Y.coeff n‖ ≤ 1 ∧ ‖b.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
      ‖X.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  obtain ⟨⟨w,hw⟩,hb',hX'⟩ := trace_slope_image (PowerSeries.map i) x y d a₁ a₃ b₂
    Y b X hY hb hX
  intro n
  refine ⟨?_,trace_slope_scaled_coeff i hi 2 (by decide) b hb' n,
    trace_slope_scaled_coeff i hi 12 (by decide) X hX' n⟩
  rw [← hw, PowerSeries.coeff_map]
  exact hi _

variable {F : Type*} [Field F] [CharZero F]

theorem trace_slope_bound_field (i : R →+* K) (hi : ∀ r, ‖i r‖ ≤ 1)
    (j : PowerSeries K →+* F) (x y d a₁ a₃ b₂ : PowerSeries R) (Y b X : F)
    (hY : Y = 2*(j.comp (PowerSeries.map i)) y +
      (j.comp (PowerSeries.map i)) a₁*(j.comp (PowerSeries.map i)) x +
      (j.comp (PowerSeries.map i)) a₃)
    (hb : 2*b = 2*(j.comp (PowerSeries.map i)) d + (j.comp (PowerSeries.map i)) a₁)
    (hX : 12*X = 12*(j.comp (PowerSeries.map i)) x + (j.comp (PowerSeries.map i)) b₂) :
    ∃ U v W : PowerSeries K, j U = Y ∧ j v = b ∧ j W = X ∧
      ∀ n : ℕ, ‖U.coeff n‖ ≤ 1 ∧ ‖v.coeff n‖ ≤ ‖(2 : K)⁻¹‖ ∧
        ‖W.coeff n‖ ≤ ‖(12 : K)⁻¹‖ := by
  simp only [RingHom.comp_apply] at hY hb hX
  have scale (c : ℕ) (hc : c ≠ 0) (z : PowerSeries K) :
      ∃ w : PowerSeries K, (c : PowerSeries K) * w = z := by
    refine ⟨PowerSeries.C (c : K)⁻¹ * z, ?_⟩
    have h : (c : PowerSeries K) * PowerSeries.C (c : K)⁻¹ = 1 := by
      simpa only [map_mul,map_natCast,map_one] using
        congrArg (PowerSeries.C (R := K)) (mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hc : (c : K) ≠ 0))
    rw [← mul_assoc,h,one_mul]
  obtain ⟨v,hv⟩ := scale 2 (by decide) (2*d.map i + a₁.map i)
  obtain ⟨W,hW⟩ := scale 12 (by decide) (12*x.map i + b₂.map i)
  let U := 2*y.map i + a₁.map i*x.map i + a₃.map i
  refine ⟨U,v,W,?_,?_,?_,trace_slope_bound i hi x y d a₁ a₃ b₂ U v W rfl hv hW⟩
  · simp only [U,map_add,map_mul,map_ofNat,hY]
  · apply mul_left_cancel₀ (show (2 : F) ≠ 0 by norm_num)
    simpa only [map_mul,map_add,map_natCast,map_ofNat,Nat.cast_ofNat,hb] using congrArg j hv
  · apply mul_left_cancel₀ (show (12 : F) ≠ 0 by norm_num)
    simpa only [map_mul,map_add,map_natCast,map_ofNat,Nat.cast_ofNat,hX] using congrArg j hW

end Q484.Crystal
