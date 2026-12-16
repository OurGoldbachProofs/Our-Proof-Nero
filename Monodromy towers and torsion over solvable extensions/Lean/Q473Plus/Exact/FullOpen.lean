import Mathlib

namespace Q473Plus.Exact
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V]

theorem clearLattice (L : Submodule ℤ_[p] V) (x : V)
    (hx : x ∈ Submodule.span ℚ_[p] (L : Set V)) :
    ∃ n : ℕ, (p : ℚ_[p])^n • x ∈ L := by
  have integral (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) (y : V) (hy : y ∈ L) : c • y ∈ L := by
    let d : ℤ_[p] := ⟨c,hc⟩
    change (algebraMap ℤ_[p] ℚ_[p] d) • y ∈ L
    rw [IsScalarTower.algebraMap_smul]
    exact L.smul_mem _ hy
  have pow (n : ℕ) : ‖(p : ℚ_[p])^n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨0,by simpa using hy⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ih ik =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨m,hm⟩ := ik
    refine ⟨n+m,?_⟩
    rw [smul_add]
    apply L.add_mem
    · rw [Nat.add_comm,pow_add,mul_smul]
      exact integral _ (pow m) _ hn
    · rw [pow_add,mul_smul]
      exact integral _ (pow n) _ hm
  | smul c y _ ih =>
    obtain ⟨n,hn⟩ := ih
    have ht : Tendsto (fun k : ℕ => (p : ℚ_[p])^k * c) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul (tendsto_const_nhds (x := c))
    obtain ⟨m,hm⟩ := (ht.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℚ_[p])‖ < 1))).exists
    refine ⟨m+n,?_⟩
    rw [pow_add,mul_smul,smul_comm ((p : ℚ_[p])^n) c,← mul_smul]
    exact integral _ (le_of_lt hm) _ hn

theorem openOfFull [CompleteSpace V] (L : Submodule ℤ_[p] V)
    (closed : IsClosed (L : Set V)) (full : Submodule.span ℚ_[p] (L : Set V) = ⊤) :
    (L : Set V) ∈ 𝓝 0 := by
  let f := fun n : ℕ => (fun x : V => (p : ℚ_[p])^n • x) ⁻¹' (L : Set V)
  have cover : ⋃ n, f n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr (clearLattice L x (by rw [full]; trivial))
  obtain ⟨n,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun n => closed.preimage (continuous_const.smul continuous_id)) cover
  let a := (p : ℚ_[p])^n
  have ha : a ≠ 0 := pow_ne_zero n (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have h : Tendsto (fun y : V => x + a⁻¹ • y) (𝓝 0) (𝓝 x) := by
    have hh : Continuous (fun y : V => x + a⁻¹ • y) := by fun_prop
    simpa only [smul_zero,add_zero] using hh.tendsto (0 : V)
  filter_upwards [h.eventually (mem_interior_iff_mem_nhds.mp hx)] with y hy
  change a • (x + a⁻¹ • y) ∈ L at hy
  rw [smul_add,smul_inv_smul₀ ha] at hy
  have hax : x ∈ f n := interior_subset hx
  exact (L.add_mem_iff_right (show a • x ∈ L from hax)).mp hy

end Q473Plus.Exact
