import Q473Plus.Exact.Split

namespace Q473Plus.Exact
open Filter

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [TopologicalSpace I] [CompactSpace I]

theorem eventualSplit (a : I → Module.End R V) (L : Submodule R V)
    (compact : IsCompact (L : Set V)) (act : Continuous fun z : I × V => a z.1 z.2)
    (H : ℕ → Set I) (dec : Antitone H) (closed : ∀ n, IsClosed (H n))
    (P : Module.End R V) (comm : ∀ i x, P (a i x) = a i (P x))
    (proj : ∀ x, P (P x) = P x)
    (fixes : ∀ i ∈ ⋂ n, H n, ∀ x, a i (P x) = P x)
    (full : IsOpen ((differencesOn a L (⋂ n, H n) ⊔ LinearMap.range P :
      Submodule R V) : Set V)) :
    ∀ᶠ n in atTop, differencesOn a L (H n) =
      differencesOn a L (⋂ k, H k) ⊔ differencesOn a (L.map P) (H n) := by
  let C := ⋂ n, H n
  let D := differencesOn a L C
  have ker : D ≤ LinearMap.ker P := by
    refine (differencesOn_le a L _ C).mpr ?_
    intro i hi x _
    rw [LinearMap.mem_ker,map_sub,comm,fixes i hi,sub_self]
  letI : CompactSpace L := isCompact_iff_compactSpace.mp compact
  let f := fun z : I × L => a z.1 z.2.val - z.2.val
  have cf : Continuous f :=
    (act.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_snd)
  let U := f ⁻¹' ((D ⊔ LinearMap.range P : Submodule R V) : Set V)
  have op : IsOpen U := full.preimage cf
  let W := fun n => (Prod.fst : I × L → I) ⁻¹' H n
  have existsN : ∃ n, W n ⊆ U := by
    refine exists_subset_nhds_of_compactSpace (V := W) (U := U) ?_
      (fun n => (closed n).preimage continuous_fst) (op.mem_nhdsSet.mpr ?_)
    · intro i j
      exact ⟨max i j,Set.preimage_mono (dec (le_max_left i j)),
        Set.preimage_mono (dec (le_max_right i j))⟩
    · intro z hz
      have hc : z.1 ∈ C := Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hz n
      have mem : f z ∈ D := (differencesOn_le a L D C).mp le_rfl z.1 hc _ z.2.property
      exact (show D ≤ D ⊔ LinearMap.range P from le_sup_left) mem
  obtain ⟨N,hN⟩ := existsN
  filter_upwards [eventually_ge_atTop N] with n hn
  refine splitDifferences a L (H n) C (Set.iInter_subset H n) P (fun i _ => comm i) ?_
  intro i hi x hx
  have mem : a i x - x ∈ D ⊔ LinearMap.range P :=
    hN (show (i,⟨x,hx⟩) ∈ W N from dec hn hi)
  obtain ⟨y,hy,_,⟨z,rfl⟩,eq⟩ := Submodule.mem_sup.mp mem
  rw [← eq,map_add,proj,LinearMap.mem_ker.mp (ker hy),zero_add,add_sub_cancel_right]
  exact hy

end Q473Plus.Exact
