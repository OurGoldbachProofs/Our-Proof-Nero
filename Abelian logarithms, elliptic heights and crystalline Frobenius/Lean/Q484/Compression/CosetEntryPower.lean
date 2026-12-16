import Q484.Corners.Bounded

noncomputable section
namespace Q484.Compression
open Q484.Corners
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]

local notation "S₀" => (fullSelectionIndices α (β × γ))
local notation "P₀" => ↥(S₀ᶜ)
local notation "F₀" => (collapsedFull P₀ (α → β))

theorem cornerEntryBound_le_exp (m J a b c d E : ℕ) {U H : ℝ}
    (hu : 0 ≤ U) (hU : U ≤ 2^a) (hH : H ≤ 2^b)
    (hc : (Fintype.card ↥S₀ : ℝ) ≤ 2^c)
    (hd : (Fintype.card (P₀ ⊕ (α → β)) : ℝ) ≤ 2^d)
    (he : (d + (c + a * Fintype.card α + b)) * (J + (F₀).card * (m-1) - 1) ≤ E) :
    cornerEntryBound α β γ m J U H ≤ 2^(E) := by
  have ht : (1 : ℝ) ≤ 2 := by norm_num
  have hp : U ^ Fintype.card α ≤ (2 : ℝ) ^ (a * Fintype.card α) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hu hU _
  have hk : max 1 (max (U ^ Fintype.card α)
      ((Fintype.card ↥S₀ : ℝ) * U ^ Fintype.card α * H)) ≤
      (2 : ℝ) ^ (c + a * Fintype.card α + b) := by
    refine max_le (one_le_pow₀ ht) (max_le (hp.trans (pow_le_pow_right₀ ht (by omega))) ?_)
    rw [pow_add, pow_add]
    refine (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (Fintype.card ↥S₀ : ℝ) * U ^ Fintype.card α)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hp (pow_nonneg hu _) (by positivity)) (by positivity)

  unfold cornerEntryBound
  refine le_trans ?_ (pow_le_pow_right₀ ht he)
  rw [pow_mul]
  refine pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
    (max_le (one_le_pow₀ ht) ?_) _
  rw [pow_add]
  exact mul_le_mul hd hk (le_trans zero_le_one (le_max_left _ _)) (by positivity)

theorem cornerEntryBound_le_pow (m J a b c d : ℕ) {U H : ℝ}
    (hu : 0 ≤ U) (hU : U ≤ 2^a) (hH : H ≤ 2^b)
    (hc : (Fintype.card ↥S₀ : ℝ) ≤ 2^c)
    (hd : (Fintype.card (P₀ ⊕ (α → β)) : ℝ) ≤ 2^d)
    (he : (d + (c + a * Fintype.card α + b)) * (J + (F₀).card * (m-1) - 1) ≤ m^3) :
    cornerEntryBound α β γ m J U H ≤ 2^(m^3) := by
  exact cornerEntryBound_le_exp α β γ m J a b c d (m^3) hu hU hH hc hd he

theorem cornerEntryBound_le_cube (m J A : ℕ) {U H : ℝ}
    (ha : 2 ≤ A) (hm : A^4 ≤ m) (hα : Fintype.card α ≤ A)
    (hu : 0 ≤ U) (hU : U ≤ 2^A) (hH : H ≤ 2^A)
    (hc : (Fintype.card ↥S₀ : ℝ) ≤ 2^A)
    (hd : (Fintype.card (P₀ ⊕ (α → β)) : ℝ) ≤ 2^A)
    (he : J + (F₀).card * (m-1) - 1 ≤ m^2) :
    cornerEntryBound α β γ m J U H ≤ 2^(m^3) := by
  apply cornerEntryBound_le_pow α β γ m J A A A A hu hU hH hc hd
  have hs : A + (A + A * Fintype.card α + A) ≤ m := by
    refine le_trans ?_ hm
    have h₂ : 4 ≤ A^2 := by nlinarith
    have h₄ := Nat.mul_le_mul_right (A^2) h₂
    nlinarith [Nat.mul_le_mul_left A hα]
  exact (Nat.mul_le_mul hs he).trans (by rw [show m * m^2 = m^3 by ring])

theorem cornerEntryBound_le_linear (m J A : ℕ) {U H : ℝ}
    (ha : 2 ≤ A) (hα : Fintype.card α ≤ A)
    (hu : 0 ≤ U) (hU : U ≤ 2^A) (hH : H ≤ 2^A)
    (hc : (Fintype.card ↥S₀ : ℝ) ≤ 2^A)
    (hd : (Fintype.card (P₀ ⊕ (α → β)) : ℝ) ≤ 2^A)
    (he : J + (F₀).card * (m-1) - 1 ≤ m*A) :
    cornerEntryBound α β γ m J U H ≤ 2^(m*A^10) := by
  apply cornerEntryBound_le_exp α β γ m J A A A A (m*A^10) hu hU hH hc hd
  have hs : A + (A + A * Fintype.card α + A) ≤ A^4 := by

    have h₂ : 4 ≤ A^2 := by nlinarith
    have h₄ := Nat.mul_le_mul_right (A^2) h₂
    nlinarith [Nat.mul_le_mul_left A hα]
  refine (Nat.mul_le_mul hs he).trans ?_
  rw [show A^4 * (m*A) = m*A^5 by ring]
  exact Nat.mul_le_mul_left m (pow_le_pow_right₀ (by omega : 1 ≤ A) (by decide))

end Q484.Compression

