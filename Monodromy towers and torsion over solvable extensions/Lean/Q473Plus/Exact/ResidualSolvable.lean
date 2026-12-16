import Q473Plus.Exact.LatticeOpenKernel
namespace Q473Plus.Exact
open Module Filter Topology
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace ℚ_[p] V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (a : G →* Module.End ℚ_[p] V)
    (L : Submodule ℤ_[p] V) (st : ∀ g x, x ∈ L → a g x ∈ L)
instance latticeNormal (n : ℕ) : (latticeKernel a L n st).Normal where
  conj_mem := by
    intro h hh g x hx
    obtain ⟨y,hy,e⟩ := hh (a g⁻¹ x) (st _ _ hx)
    refine ⟨a g y,st _ _ hy,?_⟩
    have u := congrArg (a g) e
    rw [map_sub,map_smul,← mul_apply_eq_comp (a g) (a g⁻¹),← map_mul,mul_inv_cancel,map_one] at u
    rw [map_mul,map_mul]
    exact u

theorem residual_solvable [CompactSpace G] (ca : Continuous fun z : G × V => a z.1 z.2)
    (op : IsOpen (L : Set V)) (cp : IsCompact (L : Set V)) :
    (∀ g ∈ residualCore G, ∀ x ∈ Submodule.span ℚ_[p] (L : Set V), a g x = x) ↔
      Group.IsSolvable (G ⧸ latticeKernel a L 1 st) := by
  let K := latticeKernel a L 1 st
  have ker : (QuotientGroup.mk' K).ker = K := QuotientGroup.ker_mk' K
  have o := lattice_open_kernel a L st ca op cp
  have iff := coreKillsQuotient (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
    (by rw [ker];exact o 1)
  rw [ker] at iff
  constructor
  · intro h
    apply iff.mp
    intro g hg x hx
    exact ⟨0,L.zero_mem,by rw [h g hg x (Submodule.subset_span hx),sub_self,smul_zero]⟩
  · intro h g hg x hx
    obtain ⟨k,hk⟩ := h
    have base : Subgroup.derivedSeries G k ≤ K := by
      intro b hb
      rw [← ker]
      have mem : QuotientGroup.mk' K b ∈ (Subgroup.derivedSeries G k).map (QuotientGroup.mk' K) :=
        ⟨b,hb,rfl⟩
      rw [Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective K),hk] at mem
      exact mem
    have step (n : ℕ) : Subgroup.derivedSeries G (k+n) ≤ latticeKernel a L (n+1) st := by
      induction n with
      | zero => exact base
      | succ n ih =>
        rw [← Nat.add_assoc]
        exact (Subgroup.commutator_mono ih
          ((Subgroup.derivedSeries_antitone G (Nat.le_add_right k n)).trans base)).trans
            (lattice_comm a L st (n+1))
    apply lattice_separates a L st cp g _ x hx
    intro n
    exact Subgroup.topologicalClosure_minimal _ (step n)
      ((latticeKernel a L (n+1) st).isClosed_of_isOpen (o _)) (Subgroup.mem_iInf.mp hg (k+n))
end Q473Plus.Exact
