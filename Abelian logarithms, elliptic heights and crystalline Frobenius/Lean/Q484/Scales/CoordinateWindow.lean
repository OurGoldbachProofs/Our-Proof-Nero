import Q484.Scales.CoordinateLevel
import Q484.Scales.CoordinateError
import Q484.Scales.CoordinateBits

namespace Q484.Scales
open Filter Q484.Upper
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem PaperScale.coordinate_window {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let A := (m i:ℝ)*smoothR (m i)^C
      let Z := ⌈A⌉₊
      let W := (m i:ℝ)*smoothR (m i)^(C+1)
      let Q := precision a (m i) (D i)
      let M := 2*Z
      let P := (2*U+2*M+1)*U^3
      ∀ s n p : ℕ, ∀ b B₂ B₃ α δ : ℝ, s ≤ U → n ≤ U → p ≤ 2^U →
        b ≤ (2:ℝ)^A → B₂ ≤ (2:ℝ)^A → B₃ ≤ (2:ℝ)^A →
        α ≤ (2:ℝ)^(-2*Q) → δ ≤ (2:ℝ)^(-16*(U:ℝ)*W) →
        let T := U+(U/2+Z+1)*n+1
        let bits := P+U+(2*U+2*M+T+1)+4
        (p:ℝ)*b ≤ 2^M ∧ B₂ ≤ (2:ℝ)^Z ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
        ((U+U*(s+1)+(M+1)*2+(3*U+2*M+T+4)*s+1:ℕ):ℝ) ≤ W ∧
        α ≤ (2:ℝ)^(-Q-selectionLoss U W-(((U/2:ℕ):ℝ)+1+W)*(n:ℝ)) ∧
        ((3*U+2*M+2*T+5:ℕ):ℝ) ≤ W ∧ (bits:ℝ) ≤ W ∧ B₃+δ ≤ (2:ℝ)^W ∧
        δ ≤ (2:ℝ)^(-((P+U+2:ℕ):ℝ)-(((U/2:ℕ):ℝ)+1+W)*(U:ℝ)) := by
  filter_upwards [h.coordinate_level hk hC, h.coordinate_error k ha C] with i hl he
  intro U A Z W Q M P s n p b B₂ B₃ α δ hs hn hp hb hB₂ hB₃ hα hδ T bits
  obtain ⟨hu,hz,hw,hl'⟩ := hl
  have hu' : 1024 ≤ U := hu
  have hZ : U^400 ≤ Z := hz
  have hU : U ≤ Z := by simpa only [pow_one] using
    (Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 1 ≤ 400)).trans hZ
  have h₂ : 2*Z ≤ Z*U^6 := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ ((show 2 ≤ U by omega).trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 1 ≤ 6)))
  have bound {j : ℕ} (hj : j ≤ Z*U^6) : (j:ℝ) ≤ W := (Nat.cast_le.mpr hj).trans hw
  obtain ⟨hw₁,hbits,hwidth⟩ := coordinate_bits hu' hZ hs hn
  have hbits' : (bits:ℝ) ≤ W := bound hbits
  have hP : (P:ℝ) ≤ W := (Nat.cast_le.mpr (by unfold bits; omega : P ≤ bits)).trans hbits'
  have hUW := bound ((show U ≤ 2*Z by omega).trans h₂)
  obtain ⟨ha',hd'⟩ := he P n α δ (by omega) hUW hP hn hα hδ
  obtain ⟨hm,hb'⟩ := hl' p b B₂ hp hb hB₂
  refine ⟨hm,hb',hu',by unfold M; omega,bound hw₁,ha',bound hwidth,hbits',?_,hd'⟩
  have hq : 0 ≤ (U:ℝ)*W := mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hUW)
  have hd : δ ≤ 1 := hδ.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  have hB := (hl' p b B₃ hp hb hB₃).2
  have hlw : ((Z+1:ℕ):ℝ) ≤ W := bound ((show Z+1 ≤ 2*Z by omega).trans h₂)
  have he' := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hlw
  rw [Real.rpow_natCast, pow_succ] at he'
  have hz' : (1:ℝ) ≤ 2^Z := one_le_pow₀ (by norm_num)
  change B₃ ≤ (2:ℝ)^Z at hB
  linarith only [hd,hB,hz',he']

end Q484.Scales

