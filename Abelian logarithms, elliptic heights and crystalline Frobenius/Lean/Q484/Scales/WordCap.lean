import Mathlib

namespace Q484.Scales

private theorem wordMono {a b : ℝ} (h : a ≤ b) : (2:ℝ)^a ≤ 2^b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

private theorem wordAdd {a b u v : ℝ} (ha : a ≤ (2:ℝ)^u) (hb : b ≤ (2:ℝ)^u)
    (h : u + 1 ≤ v) : a+b ≤ (2:ℝ)^v := by
  refine (add_le_add ha hb).trans (le_trans ?_ (wordMono h))
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2), Real.rpow_one]
  exact le_of_eq (by ring)

private theorem wordParts {x : ℝ} (hx : 4 ≤ x) {dim M bits w r U T : ℕ} {op disc : ℝ}
    (hop : 0 ≤ op) (hd : (dim:ℝ) ≤ 2^x) (hm : (M:ℝ) ≤ x)
    (hw : (w:ℝ) ≤ 2^x) (hr : (r:ℝ) ≤ 2^x) (hu : (U:ℝ) ≤ x)
    (ht : (T:ℝ) ≤ x) (ho : op ≤ 2^x) (hg : disc ≤ x) :
    (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
      (r:ℝ) * (1 + 2 / (2:ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits) ≤ (2:ℝ)^(10*x) ∧
    (3 * (2:ℝ)^disc) ≤ (2:ℝ)^(2*x) ∧ (2^M + 2 / (2:ℝ)^bits) ≤ (2:ℝ)^(2*x) := by
  have two : (0:ℝ) < 2 := by norm_num
  have h3 : (3:ℝ) ≤ 2^x := by
    refine le_trans ?_ (wordMono hx)
    norm_num
  have e : 2 / (2:ℝ)^bits ≤ 2 := div_le_self two.le (one_le_pow₀ (by norm_num))
  have e' : 2 / (2:ℝ)^bits ≤ 2^x := by linarith only [e,h3]
  have c : 1 + 2 / (2:ℝ)^bits ≤ 2^x := by linarith only [e,h3]
  have d : (2:ℝ)^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits ≤ 2^(6*x) := by
    apply wordAdd (u := 5*x+1)
    · rw [← Real.rpow_natCast]
      apply wordMono
      push_cast
      linarith
    · exact e'.trans (wordMono (by linarith))
    · linarith
  refine ⟨wordAdd (u := 9*x) ?_ ?_ (by linarith), ?_, ?_⟩
  · refine le_trans (b := (2:ℝ)^x * (2^x * 2^x)) ?_ ?_
    · gcongr
    · rw [← Real.rpow_add two, ← Real.rpow_add two]
      exact wordMono (by linarith)
  · refine le_trans (b := (2:ℝ)^x * 2^x * 2^(6*x)) ?_ ?_
    · gcongr
    · rw [← Real.rpow_add two, ← Real.rpow_add two]
      exact wordMono (by linarith)
  · refine (mul_le_mul h3 (wordMono hg) (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add two, two_mul]
  · refine wordAdd (u := x) ?_ e' (by linarith)
    rw [← Real.rpow_natCast]
    exact wordMono hm

theorem word_partial {x : ℝ} (hx : 4 ≤ x) {dim M bits w r U T : ℕ} {op disc : ℝ}
    (hop : 0 ≤ op) (hd : (dim:ℝ) ≤ 2^x) (hm : (M:ℝ) ≤ x)
    (hw : (w:ℝ) ≤ 2^x) (hr : (r:ℝ) ≤ 2^x) (hu : (U:ℝ) ≤ x)
    (ht : (T:ℝ) ≤ x) (ho : op ≤ 2^x) (hg : disc ≤ x) :
    (w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
      (r:ℝ) * (1 + 2 / (2:ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits) ≤ (2:ℝ)^(10*x) ∧
    (3 * (2:ℝ)^disc) * (2^M + 2 / (2:ℝ)^bits) ≤ (2:ℝ)^(10*x) ∧ (2^M + 2 / (2:ℝ)^bits) ≤ (2:ℝ)^(10*x) := by
  obtain ⟨hs,ha,hb⟩ := wordParts (bits := bits) hx hop hd hm hw hr hu ht ho hg
  refine ⟨hs, (mul_le_mul ha hb (by positivity) (by positivity)).trans ?_,
    hb.trans (wordMono (by linarith))⟩
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact wordMono (by linarith)

theorem word_cap {x : ℝ} (hx : 4 ≤ x) {dim n M bits w r U T : ℕ} {op disc : ℝ}
    (hop : 0 ≤ op) (hd : (dim:ℝ) ≤ 2^x) (hm : (M:ℝ) ≤ x)
    (hw : (w:ℝ) ≤ 2^x) (hr : (r:ℝ) ≤ 2^x) (hu : (U:ℝ) ≤ x)
    (ht : (T:ℝ) ≤ x) (ho : op ≤ 2^x) (hg : disc ≤ x) :
    0 ≤ (3 * (2:ℝ)^disc) * ((dim:ℝ)^(n+1) * (2^M + 2 / (2:ℝ)^bits)^2 *
      ((w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
      (r:ℝ) * (1 + 2 / (2:ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))^n) ∧
    (3 * (2:ℝ)^disc) * ((dim:ℝ)^(n+1) * (2^M + 2 / (2:ℝ)^bits)^2 *
      ((w:ℝ) * ((1 + 2 / (2:ℝ)^bits) * op) +
      (r:ℝ) * (1 + 2 / (2:ℝ)^bits) *
        (2^(2*U+2*M+T+1) + 2 / (2:ℝ)^bits))^n) ≤ (2:ℝ)^(((n+1:ℕ):ℝ) * (30*x)) := by
  obtain ⟨hs,ha,hb⟩ := wordParts (bits := bits) hx hop hd hm hw hr hu ht ho hg
  have two : (0:ℝ) < 2 := by norm_num
  refine ⟨by positivity, le_trans (b := (2:ℝ)^(2*x) *
    (((2:ℝ)^x)^(n+1) * ((2:ℝ)^(2*x))^2 * ((2:ℝ)^(10*x))^n)) ?_ ?_⟩
  · gcongr
  · rw [← Real.rpow_mul_natCast two.le, ← Real.rpow_mul_natCast two.le,
      ← Real.rpow_mul_natCast two.le, ← Real.rpow_add two, ← Real.rpow_add two,
      ← Real.rpow_add two]
    apply wordMono
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (show 0 ≤ x by linarith)]

end Q484.Scales
