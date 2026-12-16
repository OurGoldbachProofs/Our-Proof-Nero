import Q484.Local.DiscCutoffBudget

namespace Q484.ReceivingFull
open Q484.Local Real
noncomputable section

/-! Section 3.4. Explicit parameters for the denominator and local bounds
of receivingShift. Here t is the size of the selected correction set and
vars is the number of generators before the final specialization. -/

def discBits (threshold : ℝ) (t d vars N : ℕ) (H Hpoint : ℝ) : ℕ :=
  ⌈(threshold + (t : ℝ) * (H + (Hpoint + log N) * d + log (((d : ℝ)+1)^vars))) /
    log 2⌉₊

theorem discBits_spec (threshold : ℝ) (t d vars N : ℕ) (H Hpoint : ℝ) :
    threshold + (t : ℝ) * (H + (Hpoint + log N) * d + log (((d : ℝ)+1)^vars)) ≤
      (discBits threshold t d vars N H Hpoint : ℝ) * log 2 := by
  exact (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp (Nat.le_ceil _)

theorem discBits_upper (threshold : ℝ) (t d vars N : ℕ) (H Hpoint : ℝ) :
    (discBits threshold t d vars N H Hpoint : ℝ) * log 2 ≤
      max 0 (threshold + (t : ℝ) * (H + (Hpoint + log N) * d + log (((d : ℝ)+1)^vars))) +
        log 2 := by
  let X := threshold + (t : ℝ) * (H + (Hpoint + log N) * d + log (((d : ℝ)+1)^vars))
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have h : ⌈X / log 2⌉₊ ≤ ⌈max 0 X / log 2⌉₊ :=
    Nat.ceil_mono (div_le_div_of_nonneg_right (le_max_right _ _) h₂.le)
  have h' := Nat.ceil_lt_add_one (div_nonneg (le_max_left 0 X) h₂.le)
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h).trans h'.le) h₂.le).trans ?_
  rw [add_mul, div_mul_cancel₀ _ h₂.ne', one_mul]

def discScale (bits t c : ℕ) (Hrecv size : ℝ) : ℝ :=
  max size (max (bits : ℝ) (Hrecv / log 2 + Real.logb 2 ((t.factorial : ℝ)^c)))

theorem discScale_spec (bits t c degree : ℕ) (Hrecv size : ℝ) {δ : ℝ} (hd1 : δ ≤ 1) :
    let L := discScale bits t c Hrecv size
    0 ≤ L ∧ (2 : ℝ)^size ≤ (2 : ℝ)^L ∧
    max 1 (max ((2 : ℝ)^bits) ((2 : ℝ)^(Hrecv / log 2) * (t.factorial : ℝ)^c)) *
      (max 1 (δ/2))^degree ≤ (2 : ℝ)^L := by
  intro L
  have hb : (bits : ℝ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hL : 0 ≤ L := (Nat.cast_nonneg bits).trans hb
  have ht : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hr : Hrecv / log 2 + Real.logb 2 ((t.factorial : ℝ)^c) ≤ L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have mono := fun {x : ℝ} (hx : x ≤ L) =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hx
  refine ⟨hL, mono (le_max_left _ _), ?_⟩
  rw [max_eq_left (by linarith : δ / 2 ≤ 1), one_pow, mul_one]
  refine max_le (by simpa only [Real.rpow_zero] using mono hL) (max_le ?_ ?_)
  · simpa only [Real.rpow_natCast] using mono hb
  · have h := mono hr
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (pow_pos ht c)] at h
    exact h

theorem discScale_le {bits t c : ℕ} {Hrecv size bound : ℝ}
    (hs : size ≤ bound) (hb : (bits : ℝ) ≤ bound)
    (h : Hrecv + (c : ℝ) * log (t.factorial : ℝ) ≤ bound * log 2) :
    discScale bits t c Hrecv size ≤ bound := by
  refine max_le hs (max_le hb ?_)
  change Hrecv / log 2 + log ((t.factorial : ℝ)^c) / log 2 ≤ bound
  rw [← add_div, log_pow]
  exact (div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr h

theorem discBits_le {threshold : ℝ} {t d vars N : ℕ} {H Hpoint bound : ℝ}
    (h : max 0 (threshold + (t : ℝ) *
      (H + (Hpoint + log N) * d + log (((d : ℝ)+1)^vars))) + log 2 ≤ bound * log 2) :
    (discBits threshold t d vars N H Hpoint : ℝ) ≤ bound := by
  exact le_of_mul_le_mul_right ((discBits_upper threshold t d vars N H Hpoint).trans h)
    (log_pos (by norm_num : (1 : ℝ) < 2))

theorem discCutDegreeBudget (bitsMax d₀ order : ℕ) (radius δ prec : ℝ)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hp : 0 ≤ prec) :
    let cut := discCutoff bitsMax d₀ order radius δ (2*prec)
    let degree := 2*(cut+order)+cut
    let Hrecv := (bitsMax : ℝ)*log 2 + (d₀ : ℝ)*log (max 1 radius) +
      ((cut+order : ℕ) : ℝ)*log (1/δ)
    let budget := discCutoffCost radius δ * ((bitsMax : ℝ)+d₀+order+2*prec+1)
    (cut : ℝ) ≤ budget ∧ (degree : ℝ) ≤ budget ∧ Hrecv ≤ budget := by
  intro cut degree Hrecv budget
  obtain ⟨hg, hh⟩ := discCutoffBounds bitsMax d₀ order radius δ (2*prec)
    hd hd1 (by positivity)
  change ((3*cut+2*order : ℕ) : ℝ) ≤ budget at hg
  have he : degree = 3*cut+2*order := by unfold degree; omega
  rw [← he] at hg
  have hle : cut ≤ degree := by unfold degree; omega
  exact ⟨(Nat.cast_le.mpr hle).trans hg, hg, hh⟩

end
end Q484.ReceivingFull
