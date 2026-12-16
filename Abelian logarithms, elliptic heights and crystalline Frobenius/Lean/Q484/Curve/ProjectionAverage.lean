import Q484.Rank.PolarKernel
import Q484.Rank.ProjectionOrbit

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K]

private def projectionMaps (P : AbelianVariety K) : AddSubgroup (P.points →+ P.points) where
  carrier := {u | ∃ f : P.variety ⟶ P.variety, IsMonHom f ∧
    ∀ x : P.points, u x = Additive.ofMul (x.toMul ≫ f)}
  zero_mem' := by
    refine ⟨1, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
    · exact congrArg Additive.ofMul (MonObj.comp_one (M := P.variety) x.toMul).symm
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f * g, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.mul_def]
      infer_instance
    · change u x + v x = _
      rw [hu, hv, MonObj.comp_mul]
      rfl
  neg_mem' := by
    rintro u ⟨f, hf, hu⟩
    refine ⟨f⁻¹, inferInstance, fun x => ?_⟩
    change -(u x) = _
    rw [hu, GrpObj.comp_inv]
    rfl

set_option maxHeartbeats 1000000 in
theorem projectionAverage (P : AbelianVariety K) (G : Type*) [Group G]
    [DistribMulAction G P.points] (C : AddSubgroup P.points)
    (stable : ∀ σ : G, ∀ x ∈ C, σ • x ∈ C)
    (f : P.variety ⟶ P.variety) [IsMonHom f] (m : ℤ) (hm : m ≠ 0)
    (image : ∀ x, mapPoints P P f x ∈ C) (res : ∀ x ∈ C, mapPoints P P f x = m • x)
    (fin : (Set.range (fun σ : G => conjugateAdd σ (mapPoints P P f))).Finite)
    (geo : ∀ σ : G, ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g),
      mapPoints P P g = conjugateAdd σ (mapPoints P P f)) :
    ∃ (g : P.variety ⟶ P.variety) (_ : IsMonHom g) (n : ℤ), n ≠ 0 ∧
      (∀ σ : G, ∀ x, mapPoints P P g (σ • x) = σ • mapPoints P P g x) ∧
      (∀ x, mapPoints P P g x ∈ C) ∧ ∀ x ∈ C, mapPoints P P g x = n • x := by
  classical
  let J := Set.range (fun σ : G => conjugateAdd σ (mapPoints P P f))
  let _ : Fintype J := fin.fintype
  let _ : Nonempty J := ⟨⟨_, 1, rfl⟩⟩
  have hg : (∑ j : J, j.val) ∈ projectionMaps P := by
    apply AddSubgroup.sum_mem
    rintro ⟨_,σ,rfl⟩ _
    obtain ⟨g,hi,hg⟩ := geo σ
    change conjugateAdd σ (mapPoints P P f) ∈ projectionMaps P
    rw [← hg]
    exact ⟨g,hi,fun _ => rfl⟩
  obtain ⟨g,hi,he⟩ := hg
  have eq : mapPoints P P g = ∑ j : J, j.val := AddMonoidHom.ext (fun x => (he x).symm)
  refine ⟨g,hi,(Fintype.card J : ℤ) * m,
    mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hm, ?_⟩
  rw [eq]
  refine ⟨projectionTrace_equivariant (fun j : J => j.val)
    (conjugateAdd_perm (mapPoints P P f)),projectionTrace_mem C (fun j : J => j.val) ?_,?_⟩
  · rintro ⟨_,σ,rfl⟩ x
    exact stable σ _ (image _)
  · intro x hx
    let ev : (P.points →+ P.points) →+ P.points :=
      { toFun := fun u => u x
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    change ev (∑ j : J, j.val) = _
    rw [map_sum]
    have hv (j : J) : ev j.val = m • x := by
      obtain ⟨_,σ,rfl⟩ := j
      change σ • mapPoints P P f (σ⁻¹ • x) = m • x
      rw [res _ (stable σ⁻¹ x hx)]
      let a : P.points →+ P.points :=
        { toFun := fun y => σ • y
          map_zero' := smul_zero σ
          map_add' := smul_add σ }
      change a (m • (σ⁻¹ • x)) = m • x
      rw [map_zsmul]
      exact congrArg (m • ·) (smul_inv_smul σ x)
    simp only [hv, Finset.sum_const, Finset.card_univ, mul_smul, natCast_zsmul]

end
end Q484.Curve
