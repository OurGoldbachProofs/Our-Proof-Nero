import Q484.Curve.FieldEndAction

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

variable {k : Type} [Field k]
  (B : AbelianVariety k) (F : Type) [Field F] [Algebra k F]

theorem fieldEnd_surjective (s : fieldEndRing B F) :
    ∃ g : B.variety ⟶ B.variety, ∃ _ : IsMonHom g, fieldEnd B F g = s := by
  obtain ⟨g,hg,eg⟩ := s.property
  exact ⟨g,hg,Subtype.ext (AddMonoidHom.ext eg).symm⟩

variable [IsAlgClosed F]
set_option maxHeartbeats 1500000 in
theorem fieldEndRepresentation {S : Type*} [Ring S]
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun x : B.pointsOver F => n • x))
    (ρ : ∀ f : B.variety ⟶ B.variety, ∀ [IsMonHom f], S)
    (one : ρ (𝟙 B.variety) = 1)
    (add : ∀ f g : B.variety ⟶ B.variety, ∀ [IsMonHom f] [IsMonHom g] [IsMonHom (f * g)],
      ρ (f * g) = ρ f + ρ g)
    (mul : ∀ f g : B.variety ⟶ B.variety, ∀ [IsMonHom f] [IsMonHom g],
      ρ (g ≫ f) = ρ f * ρ g) :
    ∃ R : fieldEndRing B F →+* S,
      ∀ f : B.variety ⟶ B.variety, ∀ [IsMonHom f], R (fieldEnd B F f) = ρ f := by
  let rep := fun s => (fieldEnd_surjective B F s).choose
  letI hrep : ∀ s, IsMonHom (rep s) := fun s => (fieldEnd_surjective B F s).choose_spec.choose
  have hs (s) : fieldEnd B F (rep s) = s := (fieldEnd_surjective B F s).choose_spec.choose_spec
  let a := fun s => ρ (rep s)
  have ha (s) (g : B.variety ⟶ B.variety) [IsMonHom g] (h : s = fieldEnd B F g) :
      a s = ρ g := by
    have he := fieldEndFaithful B F div (rep s) g
      (congrArg (rationalTensor (fieldEndRing B F)) ((hs s).trans h))
    unfold a
    subst g
    rfl
  have hadd (s t) : a (s+t) = a s + a t := by
    have : IsMonHom (rep s * rep t) := by rw [CategoryTheory.Hom.mul_def]; infer_instance
    refine (ha _ (rep s * rep t) ?_).trans (add _ _)
    conv_lhs => rw [← hs s,← hs t]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ rep s) + Additive.ofMul (x.toMul ≫ rep t) =
      Additive.ofMul (x.toMul ≫ (rep s * rep t))
    rw [MonObj.comp_mul]
    rfl
  have hmul (s t) : a (s*t) = a s * a t := by
    refine (ha _ (rep t ≫ rep s) ?_).trans (mul _ _)
    conv_lhs => rw [← hs s,← hs t]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg Additive.ofMul (Category.assoc x.toMul (rep t) (rep s))
  have hone : a 1 = 1 := by
    refine (ha _ (𝟙 B.variety) ?_).trans one
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    exact congrArg Additive.ofMul (Category.comp_id x.toMul).symm
  have hzero : a 0 = 0 := by
    have h := hadd 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero (a 0)).symm)
  exact ⟨{ toFun := a, map_zero' := hzero, map_one' := hone, map_add' := hadd,
           map_mul' := hmul }, fun f _ => ha _ f rfl⟩

end
end Q484.Curve


