import Q484.Smooth.SliceRound
import Q484.Smooth.Precision

namespace Q484.Smooth
open Q484.Compression

theorem slice_precision {M U P : ℕ} (hu : 4 ≤ U) (hm : U^400 ≤ M)
    (hp : M*U^3 ≤ P) :
    (2 : ℝ)^(2*U + (U*U + U + M*U)) / 2^P ≤ 1 / 2^(U^400 + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h : U ≤ M := (Nat.le_self_pow (by decide : 400 ≠ 0) U).trans hm
  have ha : M ≤ M*U := Nat.le_mul_of_pos_right M (by omega)
  have hb : U*U ≤ M*U := Nat.mul_le_mul_right U h
  have hc : 7 ≤ U*U := by nlinarith
  calc
    _ ≤ M*U*7 := by omega
    _ ≤ M*U*(U*U) := Nat.mul_le_mul_left _ hc
    _ = M*U^3 := by ring
    _ ≤ P := hp

theorem slice_round_total {I E S W : Type*} [Fintype I] [DecidableEq I]
    [Fintype E] [Fintype W]
    (A B : S → Matrix I I ℂ) (word : W → List S)
    (out out' : Matrix E I ℂ) (input input' : Matrix I E ℂ)
    {R δ : ℝ} {U M P : ℕ}
    (h : ∀ s i j, entryApprox R δ (A s i j) (B s i j))
    (ho : ∀ i j, entryApprox R δ (out i j) (out' i j))
    (hi : ∀ i j, entryApprox R δ (input i j) (input' i j))
    (hd : Fintype.card I ≤ 2^U) (hn : ∀ w, (word w).length + 1 ≤ U)
    (hr : 0 ≤ R) (hR : R ≤ 2^M) (he : δ ≤ 1 / 2^P)
    (hc : Fintype.card (W × E × E) ≤ 2^(2*U))
    (hu : 4 ≤ U) (hm : U^400 ≤ M) (hp : M*U^3 ≤ P) :
    (∑ x, ‖slice A word out input x - slice B word out' input' x‖) ≤
      1 / (2 : ℝ)^(U^400+1) := by
  refine le_trans ?_ (slice_precision hu hm hp)
  calc
    _ ≤ ∑ _x : W × E × E, (2 : ℝ)^(U*U + U + M*U) / 2^P := by
      refine Finset.sum_le_sum fun x _ => ?_
      exact (slice_round_error A B word out out' input input' R δ h ho hi x).trans
        (roundedChain_budget hd (hn x.1) hr hR he)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc,
        pow_add (2 : ℝ) (2*U) (U*U + U + M*U)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) (by positivity)

end Q484.Smooth

