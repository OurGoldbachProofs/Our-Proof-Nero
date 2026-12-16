import Q473Plus.Cad.OpenImages
namespace Q473Plus
open Q473Plus.Cad
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem finite_residue_images (S : Set (Subgroup G)) (fin : S.Finite)
    (fg : ∀ H ∈ S, ∃ T : Finset H, Dense (Subgroup.closure (T : Set H) : Set H))
    (d : ℕ) :
    ∃ R : Set (Subgroup G), R.Finite ∧
      ∀ H ∈ S, ∀ J : Subgroup H, IsOpen (J : Set H) → 0 < J.index → J.index ≤ d →
        J.map H.subtype ∈ R := by
  classical
  let families (H : Subgroup G) := {J : Subgroup H | IsOpen (J : Set H) ∧
      0 < J.index ∧ J.index ≤ d}
  refine ⟨⋃ H ∈ S, (fun J : Subgroup H => J.map H.subtype) '' families H,
    fin.biUnion ?_, ?_⟩
  · intro H hH
    obtain ⟨T,hT⟩ := fg H hH
    apply Set.Finite.image
    apply Set.Finite.subset ((Set.finite_Icc 1 d).biUnion
      (fun n hn => finite_open_of_index T hT n (Nat.ne_of_gt hn.1)))
    rintro J ⟨hj,hp,hd⟩
    exact Set.mem_biUnion ⟨hp,hd⟩ ⟨hj,rfl⟩
  · intro H hH J hJ hp hd
    exact Set.mem_biUnion hH ⟨J,⟨hJ,hp,hd⟩,rfl⟩

end Q473Plus
