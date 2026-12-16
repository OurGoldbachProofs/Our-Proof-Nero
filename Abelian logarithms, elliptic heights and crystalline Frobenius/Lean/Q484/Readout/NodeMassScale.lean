import Q484.Scales.Absorption
import Q484.Readout.NodeMassAux

open Filter Q484.Scales Q484.Local
namespace Q484.Readout
set_option maxHeartbeats 420000

theorem nodeDiscCount (n A : ℕ) : (discIndices n A).card ≤ (A+1)^n := by
  let f : ↥(discIndices n A) → Fin n → Fin (A+1) := fun x i =>
    ⟨x.val i, Nat.lt_succ_of_le ((Finset.single_le_sum (f := x.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        ((mem_discIndices n A x.val).mp x.property))⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun he i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

private theorem nodeWidth {m : ℕ} (hm : 4 ≤ (m:ℝ)) (hr : 1 ≤ smoothR m) :
    (m:ℝ) ≤ (2:ℝ)^⌈smoothR m ^ 2⌉₊ := by
  have hx : 2 ≤ X m := by
    rw [X, Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^2) (by linarith : (2:ℝ)^2 ≤ m)
    rw [Real.log_pow, Nat.cast_ofNat] at h
    exact h
  have hy : 1 ≤ Real.logb 2 (X m) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hx
  have hxR : X m ≤ smoothR m := by
    calc
      X m = (2:ℝ)^(Real.logb 2 (X m)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < X m)).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  calc
    (m:ℝ) = (2:ℝ)^(X m) := (Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith : (0:ℝ) < m)).symm
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((hxR.trans (by nlinarith : smoothR m ≤ smoothR m ^ 2)).trans (Nat.le_ceil _))

theorem nodeMassScale {m D : ℕ → ℕ} (h : PaperScale m D) {α : ℝ} (ha : 0 ≤ α)
    {B : ℝ} (hB : 0 ≤ B) (n s d a d₀ : ℕ) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let T := precision α (m i) (D i) * R^d₀
    let W := (2:ℝ)^⌈R^2⌉₊
    ∀ (A Q : ℕ) (M : ℝ), (A:ℝ) ≤ T → (Q:ℝ) ≤ T → 0 ≤ M → M ≤ (2:ℝ)^T →
      ((discIndices n A).card : ℝ) * (((m i:ℝ)^a)^A *
        ((1 + (n:ℝ) * ((s:ℝ) * B * ((Q:ℝ) + d)))^A * M)) *
        W^(A + (Q + A*d)) ≤ (2:ℝ)^⌈precision α (m i) (D i) * R^(d₀+6)⌉₊ := by
  have mt : Tendsto (fun i => (m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.m_top
  have rt : Tendsto (fun i => smoothR (m i)) atTop atTop := smooth_top.comp h.m_top
  filter_upwards [mt.eventually (eventually_ge_atTop 4),
    mt.eventually (eventually_ge_atTop (1 + n * ((s:ℝ) * B * (1+d)))),
    rt.eventually (eventually_ge_atTop 1),
    rt.eventually (eventually_ge_atTop (2 * (3*(n:ℝ) + a + 5 + d) + 1)),
    h.D_top.eventually (eventually_ge_atTop 1), h.precision_square α (d₀:ℝ)]
    with i hx hc hr hk hd hs
  rw [Real.rpow_natCast] at hs
  intro R T W A Q M hA hQ hM hm
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ (m i:ℝ))
      (Real.one_le_rpow (by exact_mod_cast hd : 1 ≤ (D i:ℝ)) (by positivity : 0 ≤ 2*α)))
    (one_le_pow₀ hr)
  rw [pow_add R d₀ 6, ← mul_assoc (precision α (m i) (D i))]
  exact nodeMassAux n s d a A Q (nodeDiscCount n A) hB hx hr ht (nodeWidth hx hr) hc hk hs hA hQ hM hm

end Q484.Readout

