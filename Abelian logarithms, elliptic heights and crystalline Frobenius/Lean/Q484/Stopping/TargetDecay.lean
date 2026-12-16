import Q484.Stopping.TargetDecayScale
import Q484.Stopping.TargetDecayNat
import Q484.Stopping.SelectedRank
import Q484.Smooth.GlobalShiftDecay

namespace Q484.Stopping
open Q484.Smooth Q484.Scales Filter

set_option maxHeartbeats 1500000 in
theorem target_decay {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {a : ℝ} (ha : 0 ≤ a) (T C : ℝ) {d₀ : ℕ} (hd : 3 ≤ d₀)
    (hT : 0 < a ∨ T ≤ d₀) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let M := ⌈P * R ^ ((d₀+1:ℕ):ℝ)⌉₊
    let ε := (1 / 2 : ℝ) ^ (M / 4)
    let n := Fintype.card (Fin k × Fin ⌈(X (m i))^3⌉₊)
    ∀ H : ℝ, 0 ≤ H → H ≤ (m i:ℝ)*C →
    (n:ℝ) * ε * (Real.exp H + ε)^(n-1) ≤ (2:ℝ)^(-(m i:ℝ)*R^T) := by
  filter_upwards [target_decay_scale scale ha T C hT, target_rows_real scale hk]
    with i hs hn
  intro R P M ε n H hH hC
  obtain ⟨hm,hp,hr,hh,hs₀⟩ := hs
  have hr' : 32 ≤ R := hr
  have hn' : (n:ℝ) ≤ R^2 := hn.trans (by nlinarith)
  have hh' : 2*H+2 ≤ P*R :=
    (add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 2)) le_rfl).trans hh
  have hq : 3*((m i:ℝ)*R^T/3) ≤ P*R^d₀ := by
    rw [show 3*((m i:ℝ)*R^T/3) = (m i:ℝ)*R^T by ring]
    exact hs₀
  have hb := target_decay_nat hm hp hr hd hh' hn' hq
  have ht := globalShiftDecay n M H ((m i:ℝ)*R^T/3) hH hb
  rw [show -3*((m i:ℝ)*R^T/3) = -(m i:ℝ)*R^T by ring] at ht
  exact ht

end Q484.Stopping
