import Q484.Scales.CoordinateWindow
import Q484.Scales.CoordinateInitial

namespace Q484.Scales
open Filter Q484.Upper
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem PaperScale.coordinate_split {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a C E T₀ : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hT : C+1 < T₀) (hE : C ≤ E) :
    ∀ᶠ i in atTop,
      let U := auxU k (m i)
      let R := smoothR (m i)
      let A := (m i:ℝ)*R^C
      let A' := (m i:ℝ)*R^E
      let W₀ := (m i:ℝ)*R^(C+1)
      let W := (m i:ℝ)*R^(E+1)
      let Q := precision a (m i) (D i)
      let M := 2*⌈A⌉₊
      let P := (2*U+2*M+1)*U^3
      ∀ s n p : ℕ, ∀ b B₂ B₃ α δ : ℝ, s ≤ U → n ≤ U → p ≤ 2^U →
        b ≤ (2:ℝ)^A → B₂ ≤ (2:ℝ)^A' → B₃ ≤ (2:ℝ)^A →
        α ≤ (2:ℝ)^(-2*Q) → δ ≤ (2:ℝ)^(-(m i:ℝ)*R^T₀) →
        let T := U+(U/2+⌈A'⌉₊+1)*n+1
        let bits := P+U+(2*U+2*M+T+1)+4
        (p:ℝ)*b ≤ 2^M ∧ B₂ ≤ (2:ℝ)^⌈A'⌉₊ ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
        ((U+U*(s+1)+(M+1)*2+(3*U+2*M+T+4)*s+1:ℕ):ℝ) ≤ W ∧
        α ≤ (2:ℝ)^(-Q-selectionLoss U W-(((U/2:ℕ):ℝ)+1+W)*(n:ℝ)) ∧
        ((3*U+2*M+2*T+5:ℕ):ℝ) ≤ W ∧ (bits:ℝ) ≤ W ∧ B₃+δ ≤ (2:ℝ)^W₀ ∧
        δ ≤ (2:ℝ)^(-((P+U+2:ℕ):ℝ)-(((U/2:ℕ):ℝ)+1+W₀)*(U:ℝ)) := by
  filter_upwards [h.coordinate_window hk ha hC, h.coordinate_window hk ha (hC.trans hE),
    h.coordinate_initial k hT, (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)]
      with i small large hi hr
  intro U R A A' W₀ W Q M P s n p b B₂ B₃ α δ hs hn hp hb hB₂ hB₃ hα hδ T bits
  have hAA : A ≤ A' := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R from hr) hE) (Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hAA
  obtain ⟨hm,_,hu,hz,_,_,_,_,hb₃,hd⟩ :=
    small s n p b B₃ B₃ α δ hs hn hp hb hB₃ hB₃ hα (hi δ hδ)
  obtain ⟨_,hl,_,_,hw,ha',hw',hb',_,_⟩ :=
    large s n p b B₂ B₃ α 0 hs hn hp (hb.trans hpow) hB₂ (hB₃.trans hpow) hα (by positivity)
  have hM : M ≤ 2*⌈A'⌉₊ := Nat.mul_le_mul_left _ (Nat.ceil_mono hAA)
  refine ⟨hm,hl,hu,hz,le_trans ?_ hw,ha',le_trans ?_ hw',le_trans ?_ hb',hb₃,hd⟩
  · change _ ≤ ((U+U*(s+1)+(2*⌈A'⌉₊+1)*2+(3*U+2*(2*⌈A'⌉₊)+T+4)*s+1:ℕ):ℝ)
    gcongr
  · change _ ≤ ((3*U+2*(2*⌈A'⌉₊)+2*T+5:ℕ):ℝ)
    gcongr
  · unfold bits P
    change _ ≤ (((2*U+2*(2*⌈A'⌉₊)+1)*U^3+U+(2*U+2*(2*⌈A'⌉₊)+T+1)+4:ℕ):ℝ)
    gcongr

end Q484.Scales
