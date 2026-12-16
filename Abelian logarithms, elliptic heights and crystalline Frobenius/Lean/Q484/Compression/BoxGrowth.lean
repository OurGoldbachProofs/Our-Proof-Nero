import Q484.Compression.BoxEntry
import Q484.Compression.BoxMode
import Q484.Scales.PaperDefs
open Q484.Scales
noncomputable section
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem M_growth_aux (P₀ : ℕ) (c : ℝ) (hc : 0 ≤ c) (hm : 0 < P₀) (hR : 8 ≤ smoothR P₀) (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hD : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hW : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((P₀ : ℝ) * smoothR P₀ ^ c))
    (hκ : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hB : ((B : ℕ) : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hP' : P ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hf : (full.card : ℝ) ≤ (P₀ : ℝ) * smoothR P₀ ^ c)
    (hg : ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (smoothR P₀ ^ c))
    (hk : (k : ℝ) ≤ smoothR P₀ ^ c)
    (hJ : (J : ℝ) ≤ (P₀ : ℝ) * smoothR P₀ ^ c)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2 : ℝ) ^ ((P₀ : ℝ) * smoothR P₀ ^ (3*c+1))) :
    ∀ j a i l, ‖u.M j a i l‖ ≤ (2 : ℝ) ^ ((P₀ : ℝ) * smoothR P₀ ^ (3*c+1)) := by
  intro j a i l
  rcases h : u.letter j with L | r
  · exact u.M_inl_bound j L h _ (hleft j L h) a i l
  refine (u.M_bound B P hP hoff hp hs j r h a i l).trans ?_
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.cast_mul, Nat.cast_pow]
  let t := smoothR P₀ ^ c
  have ht : 1 ≤ t := Real.one_le_rpow (by linarith) hc
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hm₁ : (1 : ℝ) ≤ P₀ := by exact_mod_cast (show 1 ≤ P₀ from hm)
  have h₂ : (0 : ℝ) < 2 := by norm_num
  have hbase : max 1 (((fullᶜ).card : ℝ) * ((Fintype.card κ : ℝ) *
      ((B : ℝ) * P))) ≤ (2 : ℝ) ^ (t + (t + (t+t))) := by
    refine max_le (Real.one_le_rpow (by norm_num) (by positivity)) ?_
    rw [Real.rpow_add h₂, Real.rpow_add h₂, Real.rpow_add h₂]
    gcongr
  calc
    _ ≤ ((2 : ℝ)^t)^full.card * (2^((P₀:ℝ)*t) * (2^t)^k) *
        ((2 : ℝ)^(t + (t + (t+t))))^J := by gcongr
    _ = (2 : ℝ)^(t * full.card + ((P₀:ℝ)*t + t*k) + (t + (t + (t+t))) * J) := by
      simp only [Real.rpow_add h₂, Real.rpow_mul_natCast h₂.le]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      calc
        _ ≤ t * ((P₀:ℝ)*t) + ((P₀:ℝ)*t + t*t) + (t + (t + (t+t))) * ((P₀:ℝ)*t) := by
          gcongr
        _ ≤ (P₀:ℝ)*t^3*8 := by
          have h₁ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (P₀:ℝ)*t by positivity)
          have h₂' := mul_le_mul_of_nonneg_right ht (show 0 ≤ (P₀:ℝ)*t^2 by positivity)
          have h₃ := mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ t^2 by positivity)
          linarith [show 0 ≤ (P₀:ℝ)*t^3 by positivity]
        _ ≤ (P₀:ℝ)*t^3*smoothR P₀ := by gcongr
        _ = _ := by
          rw [Real.rpow_add (smoothR_pos P₀), Real.rpow_one, mul_comm (3 : ℝ) c,
            show (3 : ℝ) = (↑(3 : ℕ) : ℝ) by norm_num,
            Real.rpow_mul_natCast (smoothR_pos P₀).le]
          exact mul_assoc _ _ _

theorem M_growth (c : ℝ) (hc : 0 ≤ c) (hm : 0 < m) (hR : 8 ≤ smoothR m) (B : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hoff : ∀ ξ l i w a, (u.x ξ l i w a).natAbs ≤ B)
    (hp : ∀ w a i, i ∈ fullᶜ → ‖u.proper w a i‖ ≤ P)
    (hs : ∀ w a p, (u.scalar w a p).re = 0)
    (hD : (Fintype.card D : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hW : (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ c))
    (hκ : (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hB : ((B : ℕ) : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hN : (N : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hP' : P ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hf : (full.card : ℝ) ≤ (m : ℝ) * smoothR m ^ c)
    (hg : ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (smoothR m ^ c))
    (hk : (k : ℝ) ≤ smoothR m ^ c)
    (hJ : (J : ℝ) ≤ (m : ℝ) * smoothR m ^ c)
    (hleft : ∀ ξ L, u.letter ξ = .inl L → ∀ i j, ‖L i j‖ ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ (3*c+1))) :
    ∀ j a i l, ‖u.M j a i l‖ ≤ (2 : ℝ) ^ ((m : ℝ) * smoothR m ^ (3*c+1)) := by
  exact u.M_growth_aux m c hc hm hR B P hP hoff hp hs hD hW hκ hB hN hP' hf hg hk hJ hleft

end Q484.Compression.BoxInputs




