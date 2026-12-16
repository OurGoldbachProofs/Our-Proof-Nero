import Q484.Geometry.Lie
import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry Module

namespace Q484.Geometry
noncomputable section
universe u
variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (e : fieldSource K ⟶ A)

def germDifferential (a : Lie.localRing A e) : Dual K (lieSpace A e) where
  toFun D := Lie.eval A e D a
  map_add' D E := by simp
  map_smul' k D := by simp

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

theorem germDifferentials_span [FiniteDimensional K (lieSpace A e)] :
    Submodule.span K (Set.range (germDifferential A e)) = ⊤ := by
  apply top_unique
  intro v _
  by_contra hv
  obtain ⟨f, hf, h⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨D, rfl⟩ := (Module.bijective_dual_eval K (lieSpace A e)).2 f
  have hD : D = 0 := by
    unfold lieSpace at D ⊢
    apply Derivation.ext
    intro a
    exact h (Submodule.subset_span (Set.mem_range_self a))
  exact hf (by rw [hD, map_zero]; rfl)

/-- Representatives of a finite family of germs on a common open. -/
theorem chart_of_germs {ι : Type*} [Fintype ι] (g : ι → Lie.localRing A e) :
    ∃ C : RegularChart A e ι, ∀ i, C.germ i = g i := by
  choose U hu s hs using fun i => A.left.presheaf.exists_germ_eq (g i)
  let V : A.left.Opens :=
    ⟨⋂ i, (U i : Set A.left), isOpen_iInter_of_finite fun i => (U i).isOpen⟩
  have he : pointSupport A e ∈ V := Set.mem_iInter.mpr hu
  have h (i : ι) : V ≤ U i := Set.iInter_subset (fun j => (U j : Set A.left)) i
  refine ⟨⟨V, he, fun i => A.left.presheaf.map (homOfLE (h i)).op (s i)⟩, ?_⟩
  intro i
  exact (A.left.presheaf.germ_res_apply (homOfLE (h i)) _ he (s i)).trans (hs i)

/-- A given independent family is retained in a basis of regular differentials. -/
theorem completeParameters [FiniteDimensional K (lieSpace A e)]
    {ι : Type*} (g : ι → Lie.localRing A e)
    (hg : LinearIndependent K (germDifferential A e ∘ g)) :
    ∃ (s : Set (Dual K (lieSpace A e))) (_ : Fintype s)
      (C : RegularChart A e s) (b : Basis s K (Dual K (lieSpace A e))),
      (∀ j, germDifferential A e (C.germ j) = b j) ∧
      Set.range (germDifferential A e ∘ g) ⊆ Set.range b := by
  classical
  have ht : Set.range (germDifferential A e ∘ g) ⊆ Set.range (germDifferential A e) :=
    by rintro _ ⟨i, rfl⟩; exact ⟨g i, rfl⟩
  let s := hg.linearIndepOn_id.extend ht
  let b : Basis s K (Dual K (lieSpace A e)) :=
    Basis.extendLe hg.linearIndepOn_id ht (germDifferentials_span A e).ge
  have : Finite s := b.linearIndependent.finite
  let : Fintype s := Fintype.ofFinite s
  have hb (j : s) : b j = j.val := Basis.extendLe_apply_self hg.linearIndepOn_id ht (germDifferentials_span A e).ge j
  have hr : ∀ j : s, ∃ a, germDifferential A e a = b j := by
    intro j
    rw [hb]
    exact hg.linearIndepOn_id.extend_subset ht j.property
  choose a ha using hr
  obtain ⟨C, hC⟩ := chart_of_germs A e a
  refine ⟨s, inferInstance, C, b, fun j => by rw [hC, ha], ?_⟩
  exact fun v hv => ⟨⟨v, hg.linearIndepOn_id.subset_extend ht hv⟩, hb _⟩

end
end Q484.Geometry



