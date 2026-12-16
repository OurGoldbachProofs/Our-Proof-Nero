import Q484.MovingCompare.PadPair
import Q484.MovingCompare.WordRankScale
import Mathlib

namespace Q484.MovingCompare

private theorem weak_pad_word {Ξ : Type} (word : List Ξ) (cost : Ξ → ℕ)
    {padding X : ℕ} {R C C' : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcost : ∀ a ∈ word, (cost a : ℝ) * R^3 ≤ X * C)
    (hlen : (word.length : ℝ) ≤ C' * R) (hpad : (padding : ℝ) * R^2 ≤ X) :
    (((if word.isEmpty then padding else 0) + (word.map cost).sum : ℕ) : ℝ) *
      R^2 ≤ X * (1+C*C') := by
  have hs : ((word.map cost).sum : ℝ) * R^3 ≤ word.length * ((X : ℝ) * C) := by
    clear hlen
    induction word with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      rw [add_comm ((cost a : ℝ) * R^3)]
      exact add_le_add (ih (fun z hz => hcost z (List.mem_cons_of_mem _ hz)))
        (hcost a (by simp))
  have ht : ((word.map cost).sum : ℝ) * R^2 ≤ (X : ℝ) * (C*C') := by
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc, ← pow_succ]
    refine hs.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  have hp : ((if word.isEmpty then padding else 0 : ℕ) : ℝ) * R^2 ≤ X := by
    split
    · exact hpad
    · simp
  rw [Nat.cast_add, add_mul, mul_add, mul_one]
  exact add_le_add hp ht


open Q484.Smooth Q484.Stopping Q484.Compression Q484.Scales Filter Real
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem eventual_weak_cap {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {η : ℝ} (hη : 0 < η) (B B' : ℝ) (hb : 0 ≤ B) (hb' : 0 ≤ B') :
    ∀ᶠ i in atTop,
    ∀ {W : Submodule ℚ ((Fin k → Fin d) → ℚ)} {w : ℕ},
      Module.Basis (Fin w) ℤ (lattice W) →
    ∀ {C Q idx f H : ℕ}, 0 < idx → 0 < f → f ≤ auxU k (m i) →
      C * (idx * (m i ^ k)^w) = (m i ^ k)^(d^k) →
      (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log (D i))) →
    let dim := H*(m i ^ k)^(d^k*f)
    let pad := (C*(m i ^ k)^w*Q)^f * tileRows idx Q ^ f * H - dim

    ∃ q : ℕ, (waveIndices (gridY (m i))).card * q ≤ dim / (4*(auxU k (m i))^500) ∧
    ∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
      (∀ a ∈ word, (model a:ℝ) * smoothR (m i)^3 ≤ dim * B) →
      (∀ a ∈ word, (cost a:ℝ) * smoothR (m i)^3 ≤ dim * B) →
      (word.length:ℝ) ≤ B' * smoothR (m i) →
      (word.map model).sum ≤ q ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ q := by
  have hA : 0 < 8*(1+B*B') := by positivity
  filter_upwards [eventual_pad_size h hk (d^k) hη,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k ((500:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def (one_div_pos.mpr hA)] with i hs hr hu hlim
  intro W w v C Q idx f H hi hf hfu hfreq hbudget dim pad
  let R := smoothR (m i)
  let u := auxU k (m i)
  change 1 ≤ R at hr
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hup : 0 < u := hu
  have hc : 8*(1+B*B')*(u:ℝ)^500 ≤ R := by
    have hn : 0 ≤ (auxU k (m i):ℝ)^((500:ℕ):ℝ) := by positivity
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,
      abs_of_nonneg (smoothR_pos _).le,one_div,inv_mul_eq_div] at hlim
    have hlim' := (le_div_iff₀ hA).mp hlim
    rw [mul_comm]
    rw [Real.rpow_natCast] at hlim'
    exact hlim'
  have ht := pad_budget hi hf hp hbudget (hs w f (lattice_width v) hf hfu)
  have hpad : (pad:ℝ) * R^2 ≤ dim :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 2 ≤ 30)) (Nat.cast_nonneg pad)).trans
      (pad_card (H := H) hr hi hfreq ht)
  let q := ⌊(dim:ℝ)*(1+B*B')/R^2⌋₊
  have hq : (q:ℝ)*R^2 ≤ dim*(1+B*B') :=
    (le_div_iff₀ (by positivity : 0 < R^2)).mp (Nat.floor_le (by positivity))
  refine ⟨q,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*u^500)).mpr
    have hw := coordinate_grid_wave_card (m i) hr
    have he : ((waveIndices (gridY (m i))).card:ℝ)*q*(4*(u:ℝ)^500) ≤ dim := by
      apply le_of_mul_le_mul_right _ hp
      calc
        _ ≤ 2*R*q*(4*(u:ℝ)^500)*R := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw (by positivity)) (by positivity)) hp.le
        _ = (q:ℝ)*R^2*(8*(u:ℝ)^500) := by ring
        _ ≤ dim*(1+B*B')*(8*(u:ℝ)^500) := mul_le_mul_of_nonneg_right hq (by positivity)
        _ = (dim:ℝ)*(8*(1+B*B')*(u:ℝ)^500) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    exact_mod_cast he
  · intro Ξ word model cost hm hcost hl
    have hbound (c : Ξ → ℕ) (hh : ∀ a ∈ word, (c a:ℝ)*R^3 ≤ dim*B) :
        (if word.isEmpty then pad else 0) + (word.map c).sum ≤ q :=
      Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^2)).mpr (weak_pad_word word c hp hb hh hl hpad))
    exact ⟨(Nat.le_add_left _ _).trans (hbound model hm),hbound cost hcost⟩

end Q484.MovingCompare

