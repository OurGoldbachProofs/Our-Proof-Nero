import Mathlib

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {V K : Type*} [TopologicalSpace V]
    [Nonempty K] [Finite K]

theorem depthMaximum (C : Set V) (hc : IsCompact C) (f : K → V → ℚ_[p])
    (cont : ∀ j, Continuous (f j)) (nonzero : ∃ x ∈ C, ∃ j, f j x ≠ 0) :
    ∃ d : ℤ, (∀ x ∈ C, ∀ j, ‖f j x‖ ≤ ‖(p : ℚ_[p]) ^ d‖) ∧
      ∃ x ∈ C, ∃ j, ‖f j x‖ = ‖(p : ℚ_[p]) ^ d‖ := by
  classical
  obtain ⟨x,hx,j,hj⟩ := nonzero
  letI := Fintype.ofFinite K
  choose y hy hm using fun k => hc.exists_isMaxOn ⟨x,hx⟩ (cont k).norm.continuousOn
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖f i (y i)‖) Finset.univ_nonempty
  have max (z : V) (hz : z ∈ C) (i : K) : ‖f i z‖ ≤ ‖f k (y k)‖ :=
    (hm i hz).trans (hk i (Finset.mem_univ i))
  have ne : f k (y k) ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hj).trans_le (max x hx j))
  have eq : ‖f k (y k)‖ = ‖(p : ℚ_[p]) ^ (f k (y k)).valuation‖ := by
    have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [Padic.norm_eq_zpow_neg_valuation ne,
      Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),Padic.valuation_zpow,
      Padic.valuation_p,mul_one]
  exact ⟨_,fun z hz i => (max z hz i).trans_eq eq,y k,hy k,k,eq⟩

end Q473Plus.Exact
