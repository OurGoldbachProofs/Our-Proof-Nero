import Q473Plus.Exact.Residual

namespace Q473Plus.Exact
open Filter Topology

variable {p : ℕ} [Fact p.Prime] {V M G B : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [AddCommGroup M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group B] [DistribMulAction G M]

theorem quotientPrimary (q : V →+ M) (sur : Function.Surjective q)
    (op : IsOpen (q.ker : Set V)) (x : M) :
    ∃ n : ℕ, p^n • x = 0 := by
  obtain ⟨v,rfl⟩ := sur x
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p])^n • v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).smul (tendsto_const_nhds (x := v))
  obtain ⟨n,hn⟩ := (ht.eventually (op.mem_nhds q.ker.zero_mem)).exists
  refine ⟨n,?_⟩
  rw [← map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],Nat.cast_pow]
  exact hn

theorem latticeSeparates (q : V →+ M) (compact : IsCompact (q.ker : Set V))
    (a : Module.End ℚ_[p] V) (fix : ∀ x, q (a x) = q x) (x : V) : a x = x := by
  obtain ⟨C,hC⟩ := compact.isBounded.exists_norm_le
  have ht : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul (tendsto_const_nhds (x := C))
  by_contra ne
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))).exists
  let c := (p : ℚ_[p])^n
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have mem : c⁻¹ • (a x - x) ∈ q.ker := by
    rw [AddMonoidHom.mem_ker,smul_sub,← map_smul,map_sub,fix,sub_self]
  have bound := mul_le_mul_of_nonneg_left (hC _ mem) (norm_nonneg c)
  rw [← norm_smul,smul_inv_smul₀ hc] at bound
  exact (not_lt_of_ge bound) (by simpa only [c,norm_pow] using hn)

theorem coreKillsRational (q : V →+ M) (sur : Function.Surjective q)
    (op : IsOpen (q.ker : Set V)) (compact : IsCompact (q.ker : Set V))
    (a : G →* Module.End ℚ_[p] V) (act : ∀ g x, q (a g x) = g • q x)
    (f : G →* B) (onto : Function.Surjective f) (openKer : IsOpen (f.ker : Set G))
    (ker : ∀ g, g ∈ f.ker ↔ ∀ x : M, p • x = 0 → g • x = x)
    (closed : ∀ x : M, IsClosed (MulAction.stabilizer G x : Set G)) :
    (∀ g ∈ residualCore G, ∀ v, a g v = v) ↔ Group.IsSolvable B := by
  rw [← coreKillsPrimary p f onto openKer ker closed]
  constructor
  · intro h g hg n x _
    obtain ⟨v,rfl⟩ := sur x
    rw [← act,h g hg]
  · intro h g hg
    apply latticeSeparates q compact (a g)
    intro x
    obtain ⟨n,hn⟩ := quotientPrimary (p := p) q sur op (q x)
    rw [act,h g hg n _ hn]

end Q473Plus.Exact
