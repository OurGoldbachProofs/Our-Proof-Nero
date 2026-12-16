import Q484.Compression.CollapsedRank
import Q484.Upper.NodeSelectionScale
import Q484.MovingCompare.Spaces

namespace Q484.CompareFull
open Q484.Scales Q484.Compression Q484.Upper Q484.MovingCompare Filter
open scoped Classical
set_option maxHeartbeats 2400000

theorem receiveDegree {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {L Vars : Type} [Field L] [Fintype Vars] [DecidableEq Vars]
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    {b₀ : ℝ} (hb₀ : 43 ≤ b₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let size := (m:ℝ)*(D i:ℝ)^(2*exponent d k)
    ∀ (K : Type) [Field K] [Algebra L K], ∃ deg : ℕ,
      (∀ j, (MvPolynomial.map (algebraMap L K) (tensor j)).totalDegree ≤ deg) ∧
      (J+full.card*(m-1))*deg ≤ ⌊size*R^b₀⌋₊ := by
  let deg := Finset.univ.sup (fun j => (tensor j).totalDegree)
  filter_upwards [nodeSelectionScale scale (Fin 1) k (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (deg:ℝ))]
    with i hf hm hd hr hdeg
  intro m β R J P₁ full size K _ _
  refine ⟨deg, ?_, ?_⟩
  · intro j
    simp only [MvPolynomial.totalDegree,
      MvPolynomial.support_map_of_injective _ (algebraMap L K).injective]
    exact Finset.le_sup (f := fun t => (tensor t).totalDegree) (Finset.mem_univ j)
  let T := J+full.card*(m-1)
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
  have hm₀ := zero_lt_one.trans_le hm₁
  have hR : 8 ≤ R := hr
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR₁
  have hf' : (Fintype.card (Fin k → β):ℝ) ≤ R := by
    have h := (Nat.cast_le (α:=ℝ)).mpr
      (Finset.card_le_univ (fullSelectionIndices (Fin k) (β × Fin 1)))
    rw [card_fullSelectionIndices,Fintype.card_prod,Fintype.card_fin 1,mul_one] at h
    rw [Fintype.card_fun]
    exact h.trans (by simpa only [Real.rpow_one] using hf.1)
  have hT : (T:ℝ) ≤ (m:ℝ)*R^41 := by
    have h₁ : 1 ≤ (m:ℝ)*R^40 := one_le_mul_of_one_le_of_one_le hm₁ (one_le_pow₀ hR₁)
    have h₂ : (J:ℝ) < (m:ℝ)*R^20+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ := mul_le_mul hf' (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le m 1))
      (Nat.cast_nonneg _) hR₀.le
    have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR₁
      (by decide : 20 ≤ 40)) hm₀.le
    have h₅ := mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁
      (by decide : (40:ℕ) ≠ 0)) hm₀.le
    simp only [T, full, collapsedFull, Finset.card_map, Finset.card_univ, Nat.cast_add, Nat.cast_mul]
    rw [pow_succ R 40,← mul_assoc]
    linarith only [h₁,h₂,h₃,h₄,h₅,mul_le_mul_of_nonneg_left hR
      (show 0 ≤ (m:ℝ)*R^40 by positivity)]
  have hd₁ : 1 ≤ (D i:ℝ) := by exact_mod_cast hd
  have hs : (m:ℝ) ≤ size := le_mul_of_one_le_right hm₀.le
    (Real.one_le_rpow hd₁ (by unfold exponent; positivity : 0 ≤ 2*exponent d k))
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (m:ℝ)*R^41*R := mul_le_mul hT hdeg (Nat.cast_nonneg deg) (by positivity)
    _ = (m:ℝ)*R^42 := by rw [pow_succ R 41, mul_assoc]
    _ ≤ size*R^b₀ := by
      refine mul_le_mul hs ?_ (by positivity) (hm₀.le.trans hs)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hR₁ (by norm_num; linarith)

end Q484.CompareFull
