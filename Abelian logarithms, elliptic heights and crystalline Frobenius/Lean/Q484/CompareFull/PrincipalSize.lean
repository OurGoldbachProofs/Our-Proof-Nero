import Q484.CompareFull.Joint
import Q484.Smooth.WordLocal

namespace Q484.CompareFull
open Q484.Smooth Q484.Scales Filter
open scoped NumberField Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem principalLetters {K I T Ξ Ω : Type} [Field K] [NumberField K] [Fintype I]
    [DecidableEq I] {m k : ℕ} {D : Ideal (𝓞 K)} {h : ℝ}
    (z : Ω → Matrix I I K) (expand : T → Ξ → List Ω)
    (encode : T → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ) (Z : Ξ → Matrix I I K)
    (hden : ∀ a i j, IdealClears D (z a i j))
    (hall : ∀ a (τ : K →+* ℂ) i j, ‖τ (z a i j)‖ ≤ (2:ℝ)^h)
    (hexp : ∀ t l, boundedLetter m l →
      (expand t (encode t l)).length ≤ k ∧ Z (encode t l) = ((expand t (encode t l)).map z).prod) :
    (∀ t l, boundedLetter m l → ∀ i j, IdealClears (D^k) (Z (encode t l) i j)) ∧
    (∀ t l, boundedLetter m l → ∀ (τ : K →+* ℂ) i j, ‖τ (Z (encode t l) i j)‖ ≤
      ((Fintype.card I:ℝ)*(2:ℝ)^h+1)^k) := by
  have aux := fun t l (hl : boundedLetter m l) =>
    wordLocal z (expand t (encode t l)) (hexp t l hl).1
      (fun a _ => hden a) (by positivity : 0 ≤ (2:ℝ)^h) (fun a _ => hall a)
  constructor
  · intro t l hl
    rw [(hexp t l hl).2]
    exact (aux t l hl).1
  · intro t l hl
    rw [(hexp t l hl).2]
    exact (aux t l hl).2

private theorem principalSizeCore {K : Type} [Field K] [NumberField K]
    (D : Ideal (𝓞 K)) (k L : ℕ) {x h R : ℝ} (hx : 0 ≤ x)
    (hcard : x+1 ≤ (2:ℝ)^h) (hh : 0 ≤ h)
    (hR : (((2*k+1)*L:ℕ):ℝ) ≤ R)
    (hd : normalizedLogNorm D ≤ h*Real.log 2) :
    (x*(x*(2:ℝ)^h+1)^k+1)^L ≤ (2:ℝ)^(h*R) ∧
    (L:ℝ)*normalizedLogNorm (D^k) ≤ h*R*Real.log 2 := by
  let H := (2:ℝ)^h
  have hH : 1 ≤ H := Real.one_le_rpow (by norm_num) hh
  have aux (y : ℝ) (hy : 1 ≤ y) : x*y+1 ≤ y*H := by
    calc
      _ ≤ y*(x+1) := by linarith only [hy]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (zero_le_one.trans hy)
  constructor
  · calc
      _ ≤ ((x*H+1)^k * H)^L := pow_le_pow_left₀ (by positivity)
          (aux _ (one_le_pow₀ (le_add_of_nonneg_left (by positivity : 0 ≤ x*H)))) _
      _ ≤ ((H^2)^k * H)^L := by
        have he : x*H+1 ≤ H^2 := by rw [pow_two]; exact aux H hH
        gcongr
      _ = H^((2*k+1)*L) := by rw [pow_mul H (2*k+1), pow_succ H (2*k), pow_mul H 2 k]
      _ = (2:ℝ)^(h*(((2*k+1)*L:ℕ):ℝ)) := by
        rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hR hh)
  · have he : normalizedLogNorm (D^k) = (k:ℝ)*normalizedLogNorm D := by
      unfold normalizedLogNorm
      rw [map_pow, Nat.cast_pow, Real.log_pow, mul_div_assoc]
    have hk : (k:ℝ)*L ≤ R := by
      refine le_trans ?_ hR
      exact_mod_cast Nat.mul_le_mul_right L (show k ≤ 2*k+1 by omega)
    rw [he]
    calc
      _ ≤ (L:ℝ)*((k:ℝ)*(h*Real.log 2)) := by gcongr
      _ = (k:ℝ)*L*(h*Real.log 2) := by ring
      _ ≤ R*(h*Real.log 2) := mul_le_mul_of_nonneg_right hk
        (mul_nonneg hh (Real.log_pos (by norm_num)).le)
      _ = _ := by ring

theorem principalSize {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 1 ≤ u) :
    ∀ᶠ i in atTop,
      let m := seq i
      let U := auxU k m
      let R := smoothR m
      let h := (m:ℝ)*R^u
      ∀ {K I : Type} [Field K] [NumberField K] [Fintype I] {D : Ideal (𝓞 K)},
        Fintype.card I ≤ 2^(U/2) → normalizedLogNorm D ≤ h*Real.log 2 →
        ((Fintype.card I:ℝ)*((Fintype.card I:ℝ)*(2:ℝ)^h+1)^k+1)^(k*(3*2^k)) ≤
          (2:ℝ)^((m:ℝ)*R^(u+1)) ∧
        ((k*(3*2^k):ℕ):ℝ)*normalizedLogNorm (D^k) ≤ (m:ℝ)*R^(u+1)*Real.log 2 := by
  filter_upwards [scale.grid_scales hk, scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually
      (eventually_ge_atTop ((((2*k+1)*(k*(3*2^k))):ℕ):ℝ))]
    with i hg hm hlarge
  intro m U R h K I _ _ _ D hdim hd
  obtain ⟨hU,_,hr,_,_,_,hup⟩ := hg
  rw [gridY_cube] at hr hup
  have hR : 1 ≤ R := hr
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hU' : 1024 ≤ (U:ℝ) := by exact_mod_cast hU
  have he : ((U+1:ℕ):ℝ) ≤ h := by
    calc
      _ ≤ (U:ℝ)^2 := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [hU', sq_nonneg ((U:ℝ)-1)]
      _ ≤ R := (pow_le_pow_right₀ (by linarith only [hU'] : 1 ≤ (U:ℝ))
        (by decide : 2 ≤ 1203)).trans hup
      _ ≤ R^u := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR hu
      _ ≤ h := le_mul_of_one_le_left (Real.rpow_nonneg hR0.le _) hm'
  have hcard : (Fintype.card I:ℝ)+1 ≤ (2:ℝ)^h := by
    have hi : (Fintype.card I:ℝ) ≤ (2:ℝ)^U := by
      exact_mod_cast hdim.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self U 2))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    rw [Real.rpow_natCast, pow_succ]
    linarith only [hi,one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := U)]
  rw [Real.rpow_add hR0, Real.rpow_one, ← mul_assoc (m:ℝ) (R^u) R]
  exact principalSizeCore D k (k*(3*2^k)) (Nat.cast_nonneg _) hcard
    ((Nat.cast_nonneg _).trans he) hlarge hd

end Q484.CompareFull
