import Mathlib

namespace Q484.Curve
open Order TopologicalSpace Topology
open scoped ENat

variable {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]

theorem stoll_closed_curve [IrreducibleSpace X] [NoetherianSpace X]
    (s : T → X) (hs : IsInducing s) (hi : Function.Injective s)
    (hr : Set.range s = closedPoints X) (hd : topologicalKrullDim X ≤ 1) :
    ∀ Z : Set T, IsClosed Z → Z ≠ Set.univ → Z.Finite := by
  intro Z hz hn
  obtain ⟨U,hu,rfl⟩ := hs.isClosed_iff.mp hz
  obtain ⟨F,hF,hc,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hu
  rw [he,Set.sUnion_eq_biUnion,Set.preimage_iUnion]
  simp only [Set.preimage_iUnion]
  apply hF.biUnion
  intro V hV
  apply Set.Subsingleton.finite
  intro x hx y hy
  let W : IrreducibleCloseds X := ⟨V,hir V hV,hc V hV⟩
  let B : IrreducibleCloseds X := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ X,isClosed_univ⟩
  have lt : W < B := by
    refine lt_of_le_not_ge (fun _ _ => Set.mem_univ _) ?_
    intro h
    apply hn
    apply Set.eq_univ_of_forall
    intro t
    change s t ∈ U
    rw [he]
    exact Set.mem_sUnion_of_mem (h (Set.mem_univ (s t))) hV
  have hb : height B ≤ (1 : ℕ∞) := by
    have h := (height_le_krullDim B).trans hd
    exact_mod_cast h
  have hw : height W = 0 := by
    have h := (height_le_coe_iff (n := 1)).mp hb W lt
    simpa using h
  have hcl : IsClosed ({s x} : Set X) := show s x ∈ closedPoints X from
    hr ▸ Set.mem_range_self x
  let P : IrreducibleCloseds X := ⟨{s x},isIrreducible_singleton,hcl⟩
  have hp : P ≤ W := Set.singleton_subset_iff.mpr hx
  have hxy : s y ∈ ({s x} : Set X) := (height_eq_zero.mp hw hp) hy
  exact hi (Set.mem_singleton_iff.mp hxy).symm

theorem stoll_closed_dim [JacobsonSpace X]
    (s : T → X) (hs : IsInducing s) (hr : Set.range s = closedPoints X)
    (hd : 1 < topologicalKrullDim X) :
    ∃ Z : Set T, IsClosed Z ∧ Z ≠ Set.univ ∧ Z.Infinite := by
  by_contra! bad
  apply hd.not_ge
  rw [topologicalKrullDim,krullDim_eq_iSup_height]
  apply iSup_le
  intro W
  suffices height W ≤ (1 : ℕ∞) by exact_mod_cast this
  apply (height_le_coe_iff (n := 1)).mpr
  intro V hv
  have proper : s ⁻¹' (V : Set X) ≠ Set.univ := by
    intro he
    have sub : closedPoints X ⊆ (V : Set X) := by
      rw [← hr]
      rintro _ ⟨x,rfl⟩
      exact (show x ∈ s ⁻¹' (V : Set X) by rw [he]; trivial)
    have h := closure_minimal sub V.isClosed
    rw [closure_closedPoints] at h
    exact hv.not_ge (fun x _ => h (Set.mem_univ x))
  have fin := (bad _ (V.isClosed.preimage hs.continuous) proper).image s
  rw [Set.image_preimage_eq_inter_range,hr] at fin
  have hsub : ((V : Set X) ∩ closedPoints X).Subsingleton := by
    apply (fin.isDiscrete_of_subset_closedPoints Set.inter_subset_right).subsingleton_of_isPreirreducible
    have hir : IsIrreducible ((V : Set X) ∩ closedPoints X) := by
      rw [← isIrreducible_iff_closure,
        JacobsonSpace.closure_inter_closedPoints_eq_closure V.isClosed.isLocallyClosed,
        V.isClosed.closure_eq]
      exact V.isIrreducible
    exact hir.2
  obtain ⟨x,hx,hxc⟩ := nonempty_inter_closedPoints V.isIrreducible.nonempty V.isClosed.isLocallyClosed
  have hsingle : (V : Set X) ⊆ {x} := by
    have h := closure_minimal (show (V : Set X) ∩ closedPoints X ⊆ {x} from
      fun _ hy => hsub hy ⟨hx,hxc⟩) (show IsClosed ({x} : Set X) from hxc)
    rwa [JacobsonSpace.closure_inter_closedPoints_eq_closure V.isClosed.isLocallyClosed,
      V.isClosed.closure_eq] at h
  have hzero : height V = 0 := by
    apply height_eq_zero.mpr
    intro P hp
    obtain ⟨z,hz⟩ := P.isIrreducible.nonempty
    intro y hy
    rwa [Set.mem_singleton_iff.mp (hsingle hy), ← Set.mem_singleton_iff.mp (hsingle (hp hz))]
  simp [hzero]

end Q484.Curve
