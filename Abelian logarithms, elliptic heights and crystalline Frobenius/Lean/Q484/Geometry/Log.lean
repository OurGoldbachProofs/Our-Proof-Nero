import Mathlib

namespace Q484.Geometry

/- Algebraic continuation in §3, line 207. Entry into the exponential subgroup
and the local group law are the inputs from the local analytic construction. -/
variable {G V : Type*} [AddCommGroup G] [AddCommGroup V] [Module ℚ V]

private theorem log_cancel_nat {n : ℕ} (hn : 0 < n) {x y : V}
    (h : n • x = n • y) : x = y := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e := congrArg (fun z : V => (n : ℚ)⁻¹ • z) h
  change (n : ℚ)⁻¹ • (n • x) = (n : ℚ)⁻¹ • (n • y) at e
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ n y,
    inv_smul_smul₀ hn', inv_smul_smul₀ hn'] at e
  exact e

variable (U : AddSubgroup G) (localLog : U →+ V)
    (cover : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x ∈ U)

include cover in
private theorem log_solution (x : G) :
    ∃ v : V, ∀ (n : ℕ) (h : n • x ∈ U), n • v = localLog ⟨n • x, h⟩ := by
  obtain ⟨m, hm, hx⟩ := cover x
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  let u : U := ⟨m • x, hx⟩
  refine ⟨(m : ℚ)⁻¹ • localLog u, ?_⟩
  intro n h
  apply log_cancel_nat hm
  rw [smul_comm m n, ← Nat.cast_smul_eq_nsmul ℚ m ((m : ℚ)⁻¹ • localLog u),
    smul_inv_smul₀ hm', ← map_nsmul, ← map_nsmul]
  apply congrArg localLog
  apply Subtype.ext
  change n • (m • x) = m • (n • x)
  exact smul_comm _ _ _

noncomputable def globalLog : G →+ V where
  toFun x := (log_solution U localLog cover x).choose
  map_zero' := by
    have hz : (1 : ℕ) • (0 : G) ∈ U := by simp
    have h := (log_solution U localLog cover 0).choose_spec 1 hz
    have e : (⟨(1 : ℕ) • (0 : G), hz⟩ : U) = 0 := Subtype.ext (one_smul ℕ (0 : G))
    rw [one_smul, e, map_zero] at h
    exact h
  map_add' x y := by
    obtain ⟨m, hm, hx⟩ := cover x
    obtain ⟨n, hn, hy⟩ := cover y
    have hx' : (m * n) • x ∈ U := by
      rw [Nat.mul_comm, mul_smul]
      exact U.nsmul_mem hx n
    have hy' : (m * n) • y ∈ U := by
      rw [mul_smul]
      exact U.nsmul_mem hy m
    have hxy : (m * n) • (x + y) ∈ U := by
      rw [smul_add]
      exact U.add_mem hx' hy'
    apply log_cancel_nat (Nat.mul_pos hm hn)
    rw [smul_add, (log_solution U localLog cover (x + y)).choose_spec _ hxy,
      (log_solution U localLog cover x).choose_spec _ hx',
      (log_solution U localLog cover y).choose_spec _ hy', ← map_add]
    apply congrArg localLog
    apply Subtype.ext
    exact smul_add (m * n) x y

theorem globalLog_apply_subgroup (x : U) :
    globalLog U localLog cover x = localLog x := by
  have h := (log_solution U localLog cover x).choose_spec 1 (by simp)
  rw [one_smul] at h
  exact h.trans (congrArg localLog (Subtype.ext (one_smul ℕ (x : G))))

theorem globalLog_unique (f : G →+ V) (hf : ∀ x : U, f x = localLog x) :
    f = globalLog U localLog cover := by
  ext x
  obtain ⟨n, hn, hx⟩ := cover x
  apply log_cancel_nat hn
  rw [← map_nsmul, ← map_nsmul]
  exact (hf ⟨n • x, hx⟩).trans
    (globalLog_apply_subgroup U localLog cover ⟨n • x, hx⟩).symm

theorem continuous_globalLog [TopologicalSpace G] [IsTopologicalAddGroup G]
    [TopologicalSpace V] [IsTopologicalAddGroup V]
    (hU : IsOpen (U : Set G)) (hc : Continuous localLog) :
    Continuous (globalLog U localLog cover) := by
  have h : ContinuousOn (globalLog U localLog cover) (U : Set G) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc.congr (fun x => (globalLog_apply_subgroup U localLog cover x).symm)
  have h0 := h.continuousAt (hU.mem_nhds U.zero_mem)
  rw [continuous_iff_continuousAt]
  intro x
  have hs : ContinuousAt (fun y : G => y - x) x :=
    continuousAt_id.sub continuousAt_const
  have hsub : ContinuousAt (globalLog U localLog cover) (x - x) := by
    rwa [sub_self]
  have ht : ContinuousAt (fun y : G =>
      globalLog U localLog cover (y - x) + globalLog U localLog cover x) x :=
    (hsub.comp (f := fun y : G => y - x) hs).add continuousAt_const
  simpa only [map_sub, sub_add_cancel] using ht

end Q484.Geometry
