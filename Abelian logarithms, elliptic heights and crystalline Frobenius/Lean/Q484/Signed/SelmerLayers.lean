import Mathlib

namespace Q484.Signed

variable {G M : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [AddCommGroup M] [DistribMulAction G M]

theorem signed_fixed_at_layer (N : Subgroup G) (layers : ℕ → Subgroup G)
    (hd : Antitone layers) (hclosed : ∀ i, IsClosed (layers i : Set G))
    (hN : N = ⨅ i, layers i) (x : M) (ho : IsOpen {g : G | g • x = x})
    (hx : ∀ n : N, (n : G) • x = x) :
    ∃ i, ∀ n : layers i, (n : G) • x = x := by
  have hm : Antitone (fun i => (layers i : Set G)) := fun _ _ h => hd h
  have hs : (⋂ i, (layers i : Set G)) ⊆ {g : G | g • x = x} := by
    intro g hg
    exact hx ⟨g, by rw [hN, Subgroup.mem_iInf]; exact Set.mem_iInter.mp hg⟩
  obtain ⟨i, hi⟩ := exists_subset_nhds_of_compactSpace hm.directed_ge hclosed
    (ho.mem_nhdsSet.mpr hs)
  exact ⟨i, fun n => hi n.property⟩

/- Lines 3662–3667. At a chosen prime above p the finite local
   decomposition groups act through the corresponding global layers.
   Sprung Lemma 2.3 (as used in Prop. 7.3) supplies local H⁰ = 0.
   Only containment of each local image in its global layer is used. -/
theorem signed_layer_hp [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]
    (N : Subgroup G) (layers localImage : ℕ → Subgroup G)
    (hd : Antitone layers) (hclosed : ∀ i, IsClosed (layers i : Set G))
    (hN : N = ⨅ i, layers i) (hinc : ∀ i, localImage i ≤ layers i)
    (hzero : ∀ i (x : M), (∀ g : localImage i, (g : G) • x = x) → x = 0)
    (prime : ℕ) : ∀ x : M, (∀ n : N, (n : G) • x = x) → prime • x = 0 → x = 0 := by
  intro x hx _
  have ho : IsOpen {g : G | g • x = x} :=
    (isOpen_discrete ({x} : Set M)).preimage
      (show Continuous (fun g : G => g • x) from continuous_id.smul continuous_const)
  obtain ⟨i, hi⟩ := signed_fixed_at_layer N layers hd hclosed hN x ho hx
  exact hzero i x (fun g => hi ⟨g.val, hinc i g.property⟩)

end Q484.Signed
