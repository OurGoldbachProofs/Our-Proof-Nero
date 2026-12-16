import Q473Plus.Exact.PhaseInner
open Matrix Filter Topology
namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {N I J S : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Fintype J] [DecidableEq I] [Finite S]

theorem phase_rational (U : Matrix N N ℚ_[p]) (T : N → Finset I)
    (v : S → J → I → N → ℚ_[p])
    (blocks : ∀ s j, ∀ i ∈ T j, ∃ a : J → ℚ_[p], ∀ l,
      ∑ k, a k • (U *ᵥ v s k l) = if l = i then Pi.single j (1 : ℚ_[p]) else 0) :
    ∃ c : ℕ, ∀ s j, ∀ i ∈ T j, ∃ a : J → ℤ_[p], ∀ l,
      ∑ k, a k • (U *ᵥ v s k l) = if l = i then Pi.single j ((p : ℚ_[p]) ^ c) else 0 := by
  classical
  choose a ha using blocks
  have good : ∀ᶠ c : ℕ in atTop, ∀ s j i (h : i ∈ T j) k,
      ‖(p : ℚ_[p]) ^ c * a s j i h k‖ ≤ 1 := by
    simp only [eventually_all]
    intro s j i h k
    have lim : Tendsto (fun c : ℕ => (p : ℚ_[p])^c * a s j i h k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul_const (a s j i h k)
    exact (lim.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))).mono
      fun _ h => le_of_lt h
  obtain ⟨c,hc⟩ := good.exists
  refine ⟨c,fun s j i hi => ⟨fun k => ⟨_,hc s j i hi k⟩,fun l => ?_⟩⟩
  have h := congrArg (fun x : N → ℚ_[p] => (p : ℚ_[p])^c • x) (ha s j i hi l)
  rw [Finset.smul_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h.trans ?_)
  · rw [← mul_smul]; rfl
  · split <;> simp [*,Pi.single_apply,funext_iff]
end Q473Plus.Exact
