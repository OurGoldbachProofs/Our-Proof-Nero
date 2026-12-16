import Q484.Compression.CollapsedRank
import Q484.Scales.Simultaneous

namespace Q484.Upper
open Q484.Compression Q484.Scales Filter

theorem targetJetSize19 (k d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let R := ⌈smoothR m⌉₊
      let β := Fin ⌈X m ^ 3⌉₊
      let J₀ := m * R ^ (k + 65)
      J₀ ≤ m^2 ∧ ∀ P : Type,
        4*R^19*Fintype.card (Fin k × β)*d*
          (jetOrder m + (collapsedFull P (Fin k → β)).card*(m-1)) ≤ J₀ := by
  have ht : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [simultaneous_small (show (0:ℝ) < 1 by norm_num) 1 (k+65),
    smooth_top.eventually (eventually_ge_atTop ((8*k*d+1 : ℕ):ℝ)),
    ht.eventually (eventually_ge_atTop (8 * Real.log 2))] with m hs hr hx
  intro R β J₀
  have hR : 8*k*d+1 ≤ R := Nat.cast_le.mp (hr.trans (Nat.le_ceil _))
  have hp : 0 < R := by omega
  have hr₁ : 1 ≤ smoothR m := le_trans (by exact_mod_cast (show 1 ≤ 8*k*d+1 by omega)) hr
  have hx₁ : 8 ≤ X m := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hx
  have hl : 3 ≤ Real.logb 2 (X m) := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    have h := Real.log_le_log (by norm_num : (0:ℝ)<2^3)
      (show (2:ℝ)^3 ≤ X m by norm_num; exact hx₁)
    rw [Real.log_pow] at h
    simpa using h
  have hb : Fintype.card β ≤ R := by
    unfold β
    rw [Fintype.card_fin]
    apply Nat.ceil_mono
    unfold smoothR
    calc
      X m ^ 3 = ((2:ℝ) ^ Real.logb 2 (X m)) ^ (3:ℕ) := by
        rw [Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) (by linarith : 0 < X m)]
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        norm_num
        nlinarith
  have hj : jetOrder m ≤ m * R^40 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (smoothR_pos m).le (Nat.le_ceil _) _) (Nat.cast_nonneg _)
  constructor
  · have hle : R ≤ ⌈smoothR m^31⌉₊^2 :=
      (Nat.ceil_mono (show smoothR m ≤ smoothR m ^ 31 from by simpa using (pow_le_pow_right₀ hr₁ (show 1 ≤ (31:ℕ) by decide)))).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hs' : (⌈smoothR m^31⌉₊^2)^(k+65) ≤ m := by
      simp only [one_mul, Real.rpow_one] at hs
      exact_mod_cast hs.le
    exact (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hle _).trans hs')).trans_eq (pow_two m).symm
  intro P
  rw [Fintype.card_prod, collapsedFull, Finset.card_map,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin k]
  have hsum : jetOrder m + Fintype.card β ^ k * (m-1) ≤
      m * R^(k+44) + R^(k+44) * m :=
    Nat.add_le_add (hj.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by omega))))
      (Nat.mul_le_mul ((Nat.pow_le_pow_left hb k).trans (Nat.pow_le_pow_right hp (by omega)))
        (Nat.sub_le _ _))
  calc
    _ ≤ 4*R^19*(k*R)*d*(m*R^(k+44)+R^(k+44)*m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb))) hsum
    _ = 8*k*d*(m*R^(k+64)) := by ring
    _ ≤ R*(m*R^(k+64)) := Nat.mul_le_mul_right _ (by omega)
    _ = J₀ := by unfold J₀; ring

theorem targetJetSize18 (k d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let R := ⌈smoothR m⌉₊
      let β := Fin ⌈X m ^ 3⌉₊
      let J₀ := m * R ^ (k + 65)
      J₀ ≤ m^2 ∧ ∀ P : Type,
        4*R^18*Fintype.card (Fin k × β)*d*
          (jetOrder m + (collapsedFull P (Fin k → β)).card*(m-1)) ≤ J₀ := by
  filter_upwards [targetJetSize19 k d] with m h
  intro R β J₀
  refine ⟨h.1, fun P => le_trans ?_ (h.2 P)⟩
  have hp : 0 < R := Nat.ceil_pos.mpr (smoothR_pos m)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hp (by decide : 18 ≤ 19)))))

theorem targetJetSize (k d : ℕ) :
    ∀ᶠ m : ℕ in atTop,
      let R := ⌈smoothR m⌉₊
      let β := Fin ⌈X m ^ 3⌉₊
      let J₀ := m * R ^ (k + 65)
      J₀ ≤ m^2 ∧ ∀ P : Type,
        4*R^3*Fintype.card (Fin k × β)*d*
          (jetOrder m + (collapsedFull P (Fin k → β)).card*(m-1)) ≤ J₀ := by
  filter_upwards [targetJetSize18 k d] with m h
  intro R β J₀
  refine ⟨h.1, fun P => le_trans ?_ (h.2 P)⟩
  have hp : 0 < R := Nat.ceil_pos.mpr (smoothR_pos m)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hp (by decide : 3 ≤ 18)))))

end Q484.Upper



