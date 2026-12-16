import Q484.Signed.KummerLayerExtension
import Q484.Signed.KummerLayerInfinity

namespace Q484.Signed

variable (p : ℕ) {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]
    [ContinuousMul D] (tower : ℕ → Subgroup D)
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
    (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))

include hd hc in
theorem kummerLayerDescend (f : D → L) (hf : Continuous f)
    (ht : ∀ g : kummerInfinityGroup tower, ∃ n : ℕ, p^n • f g.val = 0)
    (hz : ∀ g h : kummerInfinityGroup tower,
      f (g.val*h.val) = f g.val + g.val • f h.val) :
    ∃ n : ℕ, (fun g : tower n => f g.val) ∈ kummerLayerZ p tower L n := by
  let bad : ℕ → Set D := fun n => {g | g ∈ tower n ∧ p^n • f g ≠ 0}
  have closed (n : ℕ) : IsClosed (bad n) :=
    (hc n).inter ((isClosed_discrete {x : L | p^n • x ≠ 0}).preimage hf)
  have step (n : ℕ) : bad (n+1) ⊆ bad n := by
    intro g hg
    refine ⟨hd (Nat.le_succ n) hg.1,fun h => hg.2 ?_⟩
    rw [pow_succ',mul_smul,h,smul_zero]
  have bound : ∃ n, ∀ g : tower n, p^n • f g.val = 0 := by
    by_contra h
    have ne (n : ℕ) : (bad n).Nonempty := by
      by_contra hn
      refine h ⟨n,fun g => ?_⟩
      by_contra hg
      exact hn ⟨g.val,g.property,hg⟩
    obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      bad step ne (closed 0).isCompact closed
    have hall := Set.mem_iInter.mp hg
    obtain ⟨n,hn⟩ := ht ⟨g,Subgroup.mem_iInf.mpr fun i => (hall i).1⟩
    exact (hall n).2 hn
  let pairs : ℕ → Set (D × D) := fun i => (tower i : Set D) ×ˢ (tower i : Set D)
  have anti : Antitone pairs := fun _ _ h _ hx => ⟨hd h hx.1,hd h hx.2⟩
  have pcl (i : ℕ) : IsClosed (pairs i) := (hc i).prod (hc i)
  let defect : D × D → L := fun x => f (x.1*x.2) - (f x.1 + x.1 • f x.2)
  have cont : Continuous defect :=
    (hf.comp (continuous_fst.mul continuous_snd)).sub
      ((hf.comp continuous_fst).add (continuous_fst.smul (hf.comp continuous_snd)))
  have sub : (⋂ i, pairs i) ⊆ defect ⁻¹' ({0} : Set L) := by
    intro x hx
    have hall := Set.mem_iInter.mp hx
    exact sub_eq_zero.mpr (hz ⟨x.1,Subgroup.mem_iInf.mpr fun i => (hall i).1⟩
      ⟨x.2,Subgroup.mem_iInf.mpr fun i => (hall i).2⟩)
  obtain ⟨m,hm⟩ := exists_subset_nhds_of_compactSpace anti.directed_ge pcl
    (((isOpen_discrete ({0} : Set L)).preimage cont).mem_nhdsSet.mpr sub)
  obtain ⟨n,hn⟩ := bound
  refine ⟨max n m,?_,?_,hf.comp continuous_subtype_val⟩
  · intro g
    obtain ⟨k,hk⟩ := pow_dvd_pow p (le_max_left n m)
    have he : p^n • f g.val = 0 := hn ⟨g.val,hd (le_max_left n m) g.property⟩
    change p^(max n m) • f g.val = 0
    rw [hk,mul_comm,mul_smul,he,smul_zero]
  · intro g h
    have he : defect (g.val,h.val) = 0 :=
      hm (show (g.val,h.val) ∈ pairs m from
        ⟨hd (le_max_right n m) g.property,hd (le_max_right n m) h.property⟩)
    exact sub_eq_zero.mp he

include hc in
theorem kummerLayerSurj (f : D → L) (hf : Continuous f)
    (d : kummerInfinityGroup tower → ↥(galoisPrimary p L))
    (he : ∀ g, (d g).val = f g.val)
    (hz : ∀ g h : kummerInfinityGroup tower,
      f (g.val*h.val) = f g.val + g.val • f h.val) :
    QuotientAddGroup.mk d ∈ (kummerLayerInfinity p tower L hd).range := by
  have ht (g : kummerInfinityGroup tower) : ∃ n : ℕ, p^n • f g.val = 0 := by
    rw [← he g]
    exact (d g).property
  obtain ⟨n,hn⟩ := kummerLayerDescend p tower L hd hc f hf ht hz
  exact ⟨_,kummerLayerInfinity_repr p tower L hd n f hn d he⟩

include hc in
theorem kummerLayerSurj_of_continuous [T2Space D] [TotallyDisconnectedSpace D]
    (d : kummerInfinityGroup tower → ↥(galoisPrimary p L)) (hcont : Continuous d)
    (hz : ∀ g h : kummerInfinityGroup tower,
      (d (g*h)).val = (d g).val + g.val • (d h).val) :
    QuotientAddGroup.mk d ∈ (kummerLayerInfinity p tower L hd).range := by
  have cl : IsClosed ((⨅ i, tower i : Subgroup D) : Set D) := by
    have eq : ((⨅ i, tower i : Subgroup D) : Set D) = ⋂ i, (tower i : Set D) := by
      ext g
      simp only [SetLike.mem_coe,Subgroup.mem_iInf,Set.mem_iInter]
    rw [eq]
    exact isClosed_iInter hc
  obtain ⟨f,hf,he⟩ := kummerLayerExtension (⨅ i, tower i) cl
    (fun g => (d g).val) (continuous_subtype_val.comp hcont)
  refine kummerLayerSurj p tower L hd hc f hf d (fun g => (he g).symm) ?_
  intro g h
  change f (↑(g*h)) = f g.val + g.val • f h.val
  rw [he (g*h),he g,he h]
  exact hz g h

end Q484.Signed
