import Q484.Stopping.SelectedRank
import Q484.Stopping.TargetEdgeScale19
import Q484.Stopping.TargetDecayEighth
import Q484.Stopping.TargetPassive
import Q484.Upper.TargetJetSize

namespace Q484.Stopping
open Q484.Scales Q484.Compression Q484.Upper Q484.Smooth Filter

theorem target_physical_scale {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) {B : ℝ} (hb : 1 ≤ B) (C : ℝ)
    {d₀ : ℕ} (hd : 3 ≤ d₀) :
    ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let R := ⌈x⌉₊
    let β := Fin ⌈X (m i)^3⌉₊
    let n := Fintype.card (Fin k × β)
    let J := m i * R ^ (k+65)
    let N := m i ^ k
    let M := ⌈precision 0 (m i) (D i) * x ^ ((d₀+2:ℕ):ℝ)⌉₊
    let ε := (1/2:ℝ)^(M/4)
    8 ≤ x ∧ 0 < J ∧ n ≤ R^2 ∧ (2*R^19)*(k*m i) ≤ N ∧
    1+(d:ℝ)*(B*(N+(N:ℝ)*J)) ≤ Real.exp (x^2) ∧
    (∀ P : Type, 4*R^19*n*d*(jetOrder (m i) +
      (collapsedFull P (Fin k → β)).card*(m i-1)) ≤ J) ∧
    ∀ H : ℝ, 0 ≤ H → H ≤ (m i:ℝ)*C →
      (n:ℝ)*ε*(Real.exp H+ε)^(n-1) ≤ (1/2:ℝ)^(M/8) := by
  have h : 0 < k := by omega
  filter_upwards [target_rows_real scale h, target_rows scale h, target_edge_scale19 scale hk,
    target_passive scale h d hb, scale.m_top.eventually (targetJetSize19 k d),
    scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 16 (2*C+2)))]
    with i hn hn' he hp hj hm hr
  intro x R β n J N M ε
  have hx : 16 ≤ x := (le_max_left _ _).trans hr
  have hc : 2*C+2 ≤ x := (le_max_right _ _).trans hr
  have hR : 0 < R := Nat.ceil_pos.mpr (by linarith : 0 < x)
  have hJ : 0 < J := Nat.mul_pos hm (pow_pos hR _)
  refine ⟨by linarith,hJ,hn',he,hp.1,hj.2,?_⟩
  intro H hh hb'
  exact target_decay_eighth n M H hh (target_decay_eighth_scale (D:=D i)
    (by exact_mod_cast hm : 1 ≤ (m i:ℝ)) hx hc hd hb' hn)

end Q484.Stopping
