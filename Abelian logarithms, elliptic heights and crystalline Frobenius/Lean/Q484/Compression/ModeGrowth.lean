import Q484.Compression.CoordinateEntry
import Q484.Scales.PaperDefs
open Q484.Scales
noncomputable section
namespace Q484.Compression.CoordinateInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CoordinateInputs Ξ X D κ W k m J d₀ N full q)

theorem M_growth (c : ℝ) (hc : 0 ≤ c) (hm : 0 < m) (hR : 8 ≤ smoothR m) (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ w j a, (u.offset ξ w j a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a, (u.scalar w a).re = 0)
    (hD : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hW : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ c))
    (hκ : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hB : ((N - 1 + B : ℕ) : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hP' : P ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hf : (full.card : ℝ) ≤ (m : ℝ) * smoothR m ^ c)
    (hg : ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hk : (k : ℝ) ≤ smoothR m ^ c)
    (hJ : (J : ℝ) ≤ (m : ℝ) * smoothR m ^ c) :
    ∀ j a i l, ‖u.M j a i l‖ ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ (3*c+1)) := by
  intro j a i l
  refine (u.M_bound B P hP hoff hp hs j a i l).trans ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.cast_mul, Nat.cast_pow]
  let t := smoothR m ^ c
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) hc
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hbase : max 1 (((fullᶜ).card : ℝ) * ((Fintype.card κ : ℝ)^k *
      (((N - 1 + B : ℕ) : ℝ)^k * P))) ≤ (2 : ℝ) ^ (t + (t*k + (t*k+t))) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le]
    gcongr
  calc
    _ ≤ ((2 : ℝ)^t)^full.card * (2^((m:ℝ)*t) * (2^t)^k) *
        ((2 : ℝ)^(t + (t*k + (t*k+t))))^J := by gcongr
    _ = (2 : ℝ)^(t * full.card + ((m:ℝ)*t + t*k) + (t + (t*k + (t*k+t))) * J) := by
      simp only [Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ t * ((m:ℝ)*t) + ((m:ℝ)*t + t*t) + (t + (t*t + (t*t+t))) * ((m:ℝ)*t) := by
          gcongr
        _ ≤ (m:ℝ)*t^3*8 := by
          have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℝ)*t by positivity)
          have h₂' := mul_le_mul_of_nonneg_right ht (show 0 ≤ (m:ℝ)*t^2 by positivity)
          have h₃ := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ t^2 by positivity)
          linarith [show 0 ≤ (m:ℝ)*t^3 by positivity]
        _ ≤ (m:ℝ)*t^3*smoothR m := by gcongr
        _ = _ := by
          rw [Real.rpow_add (smoothR_pos m), Real.rpow_one, mul_comm (3 : ℝ) c,
            show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
            Real.rpow_mul_natCast (smoothR_pos m).le]
          exact mul_assoc _ _ _

end Q484.Compression.CoordinateInputs
