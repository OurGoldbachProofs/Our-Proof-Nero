import Q484.Tensor.CapacityH
import Q484.Tensor.CapacityD
import Q484.Tensor.CapacityRest
import Q484.Tensor.CapacityV
import Q484.Tensor.CapacityLimits
import Q484.Tensor.CapacityModulus

namespace Q484.Tensor
open Q484.Smooth Q484.Compression Q484.Scales Filter Real
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem capacity_mult {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ j in atTop,
    let m := seq j
    let D := deg j
    let full := ⌈(X m)^3⌉₊^k
    let rest := (1+⌈(X m)^3⌉₊)^k-full
    let U := auxU k m
    let V := U*((waveIndices (gridY m)).card+1)
    ∀ {d H t : ℕ} {W : Type} [Fintype W]
      (idx : ((Fin k → Fin (m^k)) × (W × JetIndex t (jetOrder m))) ≃ Fin H),
      t ≤ c*rest → Fintype.card W ≤ m^(c*rest) → 0 < H →
      (Fin d ≃ sliceData H (b*full) (m^k) (gridS k m)) → 0 < d →
      let L := log d + log H + 1 + 7*log 2 + 600*log U
      exp L ≤ (D:ℝ)^((η/4)*full) ∧
      2*exp L*(V:ℝ)^1000 ≤ (((m^k)^(b*full):ℕ):ℝ) := by
  let C : ℝ := 2*((k:ℝ)*k+(3*c)) + 21*b + 601
  have hc : 0 < C := by unfold C; positivity
  let ε := (η/4)/C
  have hε : 0 < ε := by unfold ε; positivity
  filter_upwards [capacityRest scale hk hε, capacity_limits scale hε,
    capacityV scale k hε, capacityV scale k (by norm_num : (0:ℝ)<1/4000)]
    with j hrest hl hv hv'
  intro m D full rest U V d H t W inst idx ht hw hH data hd L
  obtain ⟨hD,hdm,hlen,hjet,hR,hconst⟩ := hl
  have hf : 1 ≤ full := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hlen))
  have hf' : (1:ℝ) ≤ full := by exact_mod_cast hf
  have hp : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hlog : 0 ≤ log (D:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ D by omega))
  have h₁ := capacity_H (c:=1) idx ht hH (by simpa only [one_mul] using hw) hjet
  have h₂ := capacity_d b full m k data hd hH
  have h₃ : (rest:ℝ)*log m ≤ ε*full*log D := hrest.1
  have h₄ : log m ≤ ε*full*log D := hrest.2
  have h₅ : log U ≤ ε*log D := hv.2
  have h₆ : ε*log D ≤ ε*full*log D := by
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hε.le hf') hlog
  have h₇ : log 2 ≤ ε*log D := by linarith [show 0 ≤ log 2 from log_nonneg (by norm_num)]
  have h₈ : C*ε = η/4 := mul_div_cancel₀ _ hc.ne'
  have h₉ : log H ≤ ((k:ℝ)*k+(3*c))* (ε*full*log D) := by
    push_cast at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (k:ℝ)*k by positivity),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 3*(c:ℝ) by positivity)]
  have hL : L ≤ log (D:ℝ)*((η/4)*full) := by
    unfold L
    rw [← h₈]
    unfold C
    rw [Nat.cast_mul] at h₂
    have hs : log 2 + 20 * log (smoothR m) ≤ 21 * (ε*log D) := by linarith
    linarith only [h₂,h₉,hconst,h₅,h₆,
      mul_le_mul_of_nonneg_left hs (show 0 ≤ (b:ℝ)*full by positivity)]
  have he : exp L ≤ (D:ℝ)^((η/4)*full) := by
    rw [Real.rpow_def_of_pos hp]
    exact exp_le_exp.mpr hL
  exact ⟨he,capacity_modulus hη' hb hf hk hdm hD hv'.1 he⟩

end Q484.Tensor
