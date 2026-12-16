import Q473Plus.Effect.EuclideanGram
namespace Q473Plus.Effect.Coleman
open Module
variable {A W : Type*} [AddCommGroup A] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {n : ℕ}

theorem independent_lattice (b : Basis (Fin n) ℤ A) (f : A →+ W)
    (hf : Function.Injective f) [DiscreteTopology (LinearMap.range f.toIntLinearMap)]
    [IsZLattice ℝ (LinearMap.range f.toIntLinearMap)] :
    LinearIndependent ℝ (fun j => f (b j)) := by
  let e := LinearEquiv.ofInjective f.toIntLinearMap hf
  let c := b.map e
  have h := (c.ofZLatticeBasis ℝ (LinearMap.range f.toIntLinearMap)).linearIndependent
  have he : (fun j => f (b j)) = ⇑(c.ofZLatticeBasis ℝ (LinearMap.range f.toIntLinearMap)) := by
    funext j
    rw [Basis.ofZLatticeBasis_apply]
    rfl
  rw [he]
  exact h

open Submodule

theorem independent_discrete (b : Basis (Fin n) ℤ A) (f : A →+ W)
    (hf : Function.Injective f) [DiscreteTopology (LinearMap.range f.toIntLinearMap)] :
    LinearIndependent ℝ (fun j => f (b j)) := by
  let L := LinearMap.range f.toIntLinearMap
  let S := span ℝ (L : Set W)
  let u : A →+ S := f.codRestrict S.toAddSubgroup
    (fun a => Submodule.subset_span (show f a ∈ L from ⟨a,rfl⟩))
  let M := LinearMap.range u.toIntLinearMap
  have hmap : S.subtype '' (M : Set S) = (L : Set W) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨u x,⟨x,rfl⟩,rfl⟩
  have hm : (M : Set S) = S.subtype ⁻¹' (L : Set W) := by
    rw [← hmap, Set.preimage_image_eq _ S.injective_subtype]
  have : DiscreteTopology M := by
    change DiscreteTopology (M : Set S)
    rw [hm]
    exact DiscreteTopology.preimage_of_continuous_injective (L : Set W)
      (LinearMap.continuous_of_finiteDimensional S.subtype) S.injective_subtype
  have : IsZLattice ℝ M := ⟨by
    rw [← (Submodule.map_injective_of_injective S.injective_subtype).eq_iff,
      Submodule.map_span, Submodule.map_top, range_subtype, hmap]⟩
  have hu : Function.Injective u := fun _ _ h => hf (congrArg Subtype.val h)
  exact (independent_lattice b u hu).map' S.subtype S.ker_subtype

end Q473Plus.Effect.Coleman


