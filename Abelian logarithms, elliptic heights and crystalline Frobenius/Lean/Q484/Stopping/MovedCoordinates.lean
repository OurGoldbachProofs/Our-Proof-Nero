import Q484.Stopping.Graph

namespace Q484.Stopping

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {W B : Submodule K V}

private theorem sum_bijective (h : IsCompl W B) :
    Function.Bijective (W.subtype.coprod B.subtype) := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro p hp
    change p.1.val + p.2.val = 0 at hp
    have he := eq_neg_of_add_eq_zero_left hp
    have hz : p.1.val = 0 := Submodule.disjoint_def.mp h.disjoint _ p.1.property
      (he.symm ▸ B.neg_mem p.2.property)
    rw [hz, zero_add] at hp
    exact Prod.ext (Subtype.ext hz) (Subtype.ext hp)
  · intro x
    have hx : x ∈ W ⊔ B := by rw [h.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩

noncomputable def splitCoordinates (h : IsCompl W B) : V ≃ₗ[K] W × B :=
  (LinearEquiv.ofBijective (W.subtype.coprod B.subtype) (sum_bijective h)).symm

noncomputable def pulledGraph (h : IsCompl W B) (f : B →ₗ[K] W) : Submodule K V :=
  (LinearMap.ker (graphProjection f)).comap (splitCoordinates h).toLinearMap

theorem moved_coordinates [FiniteDimensional K V] (h : IsCompl W B) (γ : V ≃ₗ[K] V)
    (hm : W.map γ.toLinearMap ≠ W) :
    ∃ (u : W →ₗ[K] W) (v : W →ₗ[K] B),
      Function.Injective (u.prod v) ∧ v ≠ 0 ∧
      (∀ x : W, (u x, v x) = splitCoordinates h (γ.symm x.val)) ∧
      ∀ (f : B →ₗ[K] W) (x : W), graphProjection f (u x, v x) = 0 ↔
        x.val ∈ (pulledGraph h f).map γ.toLinearMap := by
  let g := (splitCoordinates h).toLinearMap.comp (γ.symm.toLinearMap.comp W.subtype)
  let u := (LinearMap.fst K W B).comp g
  let v := (LinearMap.snd K W B).comp g
  have hg (x : W) : (u x, v x) = splitCoordinates h (γ.symm x.val) := rfl
  refine ⟨u, v, ?_, ?_, hg, ?_⟩
  · intro x y he
    exact Subtype.ext (γ.symm.injective ((splitCoordinates h).injective he))
  · intro hv
    apply hm
    have hw : W ≤ W.map γ.toLinearMap := by
      intro x hx
      have he := (splitCoordinates h).symm_apply_apply (γ.symm x)
      rw [← hg (⟨x, hx⟩ : W), hv, LinearMap.zero_apply] at he
      change (u ⟨x, hx⟩).val + (0 : V) = γ.symm x at he
      rw [add_zero] at he
      exact ⟨γ.symm x, he ▸ (u ⟨x, hx⟩).property, γ.apply_symm_apply x⟩
    let t : W →ₗ[K] W.map γ.toLinearMap :=
      (γ.toLinearMap.comp W.subtype).codRestrict _ (fun x => ⟨x.val, x.property, rfl⟩)
    have ht : Function.Bijective t := by
      constructor
      · intro x y he
        exact Subtype.ext (γ.injective (congrArg Subtype.val he))
      · rintro ⟨_, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    exact (Submodule.eq_of_le_of_finrank_eq hw
      (LinearEquiv.ofBijective t ht).finrank_eq).symm
  · intro f x
    rw [hg]
    constructor
    · intro hx
      exact ⟨γ.symm x.val, hx, γ.apply_symm_apply _⟩
    · rintro ⟨y, hy, he⟩
      change γ y = x.val at he
      rw [← he, γ.symm_apply_apply]
      exact hy

end Q484.Stopping


