import Q473Plus.Exact.DepthMaximum

namespace Q473Plus.Exact
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {V I K : Type*} [TopologicalSpace V]
    [Zero V] [Finite K]

theorem coordinateDepthAny (L : ℕ → Set V) (compact : ∀ n, IsCompact (L n))
    (shrink : ∀ U ∈ 𝓝 (0 : V), ∀ᶠ n in atTop, L n ⊆ U)
    (f : I → K → V → ℚ_[p]) (cont : ∀ i j, Continuous (f i j))
    (zero : ∀ i j, f i j 0 = 0)
    (active : ∀ n i, ∃ x ∈ L n, ∃ j, f i j x ≠ 0) :
    ∃ d : ℕ → I → ℤ,
      (∀ n, ∀ x ∈ L n, ∀ i j, ‖f i j x‖ ≤ ‖(p : ℚ_[p]) ^ d n i‖) ∧
      (∀ n i, ∃ x ∈ L n, ∃ j, ‖f i j x‖ = ‖(p : ℚ_[p]) ^ d n i‖) ∧
      ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ) := by
  choose d upper hit using fun n i => (fun (h : Nonempty K) => letI := h; depthMaximum (L n) (compact n) (f i) (cont i) (active n i)) (by
    obtain ⟨_,_,j,_⟩ := active n i
    exact ⟨j⟩)
  refine ⟨d,fun n x hx i j => upper n i x hx j,hit,?_⟩
  intro i c
  obtain ⟨m,hm⟩ := exists_nat_gt c
  have pn : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h (j : K) : ∀ᶠ n in atTop, ∀ x ∈ L n, ‖f i j x‖ < ‖(p : ℚ_[p]) ^ (m : ℤ)‖ := by
    apply shrink {x | ‖f i j x‖ < ‖(p : ℚ_[p]) ^ (m : ℤ)‖}
    apply (isOpen_lt (cont i j).norm continuous_const).mem_nhds
    simp only [Set.mem_setOf_eq,zero,norm_zero]
    exact norm_pos_iff.mpr (zpow_ne_zero _ pn)
  apply eventually_atTop.mp
  filter_upwards [eventually_all.mpr h] with n hn
  obtain ⟨x,hx,j,hj⟩ := hit n i
  have lt := hn j x hx
  rw [hj,Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),
    Padic.norm_eq_zpow_neg_valuation (zpow_ne_zero _ pn),
    Padic.valuation_zpow,Padic.valuation_zpow,Padic.valuation_p,mul_one,mul_one,
    zpow_lt_zpow_iff_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt :
      (1 : ℝ) < p),neg_lt_neg_iff] at lt
  exact hm.trans (by exact_mod_cast lt)

end Q473Plus.Exact
