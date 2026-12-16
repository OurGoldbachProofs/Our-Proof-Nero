import Q473Plus.Exact.LatticeKernel
import Q473Plus.Exact.FullOpen
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (a : G →* Module.End ℚ_[p] V)
    (L : Submodule ℤ_[p] V) (st : ∀ g x, x ∈ L → a g x ∈ L)

theorem lattice_open_kernel (ca : Continuous fun z : G × V => a z.1 z.2)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V)) (n : ℕ) :
    IsOpen (latticeKernel a L n st : Set G) := by
  let c := (p : ℚ_[p])^n
  have hc : c ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  let f := fun z : G × V => c⁻¹ • (a z.1 z.2 - z.2)
  have cf : Continuous f := (ca.sub continuous_snd).const_smul _
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have sub : ({g} : Set G) ×ˢ (L : Set V) ⊆ f ⁻¹' (L : Set V) := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    change b = g at hb
    subst b
    obtain ⟨y,hy,e⟩ := hg x hx
    change c⁻¹ • (a g x - x) ∈ L
    rw [e,inv_smul_smul₀ hc]
    exact hy
  obtain ⟨u,v,ou,_,hu,hv,inc⟩ :=
    generalized_tube_lemma isCompact_singleton cp (op.preimage cf) sub
  refine mem_of_superset (ou.mem_nhds (hu (Set.mem_singleton g))) ?_
  intro b hb x hx
  exact ⟨_,inc (show (b,x) ∈ u ×ˢ v from ⟨hb,hv hx⟩),(smul_inv_smul₀ hc (a b x - x)).symm⟩

theorem lattice_separates (cp : IsCompact (L : Set V)) (g : G)
    (hg : ∀ n : ℕ, g ∈ latticeKernel a L (n+1) st)
    (x : V) (hx : x ∈ Submodule.span ℚ_[p] (L : Set V)) : a g x = x := by
  obtain ⟨k,hk⟩ := clearLattice L x hx
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let z := (p : ℚ_[p])^k • x
  suffices h : a g z = z by
    unfold z at h
    rw [map_smul] at h
    have hh := congrArg (fun w : V => ((p : ℚ_[p])^k)⁻¹ • w) h
    simpa only [inv_smul_smul₀ (pow_ne_zero k hp)] using hh
  obtain ⟨C,hC⟩ := cp.isBounded.exists_norm_le
  by_contra ne
  have lim : Tendsto (fun n : ℕ => ‖(p : ℚ_[p])‖^n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).mul (tendsto_const_nhds (x := C))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr ne))))
  obtain ⟨y,hy,e⟩ := hg n z hk
  have lt := hn (n+1) (Nat.le_succ n)
  rw [e,norm_smul,norm_pow] at lt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (hC _ hy) (by positivity : 0 ≤ ‖(p : ℚ_[p])‖^(n+1)))) lt
end Q473Plus.Exact
