import Q484.Scales.CoordinateSplit
import Q484.Scales.CoordinateGrid
import Q484.Stopping.NodeMatrix

namespace Q484.Stopping
open Filter Q484.Upper Q484.Scales Q484.Smooth
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

theorem node_coordinates {m D : ℕ → ℕ} (h : PaperScale m D)
    {k b : ℕ} (hk : 0 < k) (hb : 0 < b) {a C E T₀ : ℝ} (ha : 0 < a) (hC : 1 ≤ C)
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
      let x := gridY (m i)
      let s := gridS k (m i)
      let n := k*(3*2^k)
      let m₁ := b * ⌈(X (m i))^3⌉₊^k
      let N := (m i)^k
      0 ≤ x ∧ (U:ℝ)^1203 ≤ x^3 ∧ (waveIndices x).card ≤ 2^U ∧ n ≤ U ∧
      m₁*s+1 ≤ U ∧ 0 < m₁*s ∧ ((m₁*s:ℕ):ℝ) ≤ U ∧
      2^(s-1)*⌊x^3/2⌋₊ < N ∧
      ∀ l : ℕ, l ≤ U → ∀ B₂ B₃ α δ : ℝ, B₂ ≤ (2:ℝ)^A' → B₃ ≤ (2:ℝ)^A →
        α ≤ (2:ℝ)^(-2*Q) → δ ≤ (2:ℝ)^(-(m i:ℝ)*R^T₀) →
        let T := U+(U/2+⌈A'⌉₊+1)*n+1
        let bits := P+U+(2*U+2*M+T+1)+4
        (N:ℝ)^m₁ * Real.exp (((k:ℝ)+6)*m i*Real.log (m i)) ^ l ≤ 2^M ∧
        B₂ ≤ (2:ℝ)^⌈A'⌉₊ ∧ 1024 ≤ U ∧ U^400 ≤ 2*U+2*M+1 ∧
        ((U+U*(m₁*s+1)+(M+1)*2+(3*U+2*M+T+4)*(m₁*s)+1:ℕ):ℝ) ≤ W ∧
        α ≤ (2:ℝ)^(-Q-selectionLoss U W-(((U/2:ℕ):ℝ)+1+W)*(n:ℝ)) ∧
        ((3*U+2*M+2*T+5:ℕ):ℝ) ≤ W ∧ (bits:ℝ) ≤ W ∧ B₃+δ ≤ (2:ℝ)^W₀ ∧
        δ ≤ (2:ℝ)^(-((P+U+2:ℕ):ℝ)-(((U/2:ℕ):ℝ)+1+W₀)*(U:ℝ)) := by
  filter_upwards [h.coordinate_split hk ha (zero_le_one.trans hC) hT hE,
    h.coordinate_grid hk hb, node_matrix h hk,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with i split grid mat hr
  intro U R A A' W₀ W Q M P x s n m₁ N
  obtain ⟨_,hx,hx',hwave,hn,hs,hs',hsU,hrad,hN,_⟩ := grid
  refine ⟨hx,hx',hwave,hn,hs,hs',hsU,hrad,?_⟩
  intro l hl B₂ B₃ α δ hB₂ hB₃ hα hδ
  have hmat := mat l hl
  have hR : R^1 ≤ R^C := by
    simpa only [pow_one, Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ R from hr) hC
  have hbound := hmat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (m i))))
  have result := split (m₁*s) n (N^m₁) _ B₂ B₃ α δ (Nat.le_of_succ_le hs) hn hN
    hbound hB₂ hB₃ hα hδ
  simpa only [Nat.cast_pow] using result

end Q484.Stopping
