import Q484.Height.SectionEquivariance

namespace Q484.Height

variable {A M T : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup T]
    (N : ℕ) (i : M →+ T) (p : T →+ A) (inj : Function.Injective i)
    (exactness : ∀ y, p y = 0 → ∃ z, i z = y)
    (s : killedBy N A →+ killedBy N T)
    (split : ∀ a, torsionProjection N p (s a) = a)

include inj exactness split in
private theorem sectionValue_exists (y : killedBy N T) :
    ∃ z : killedBy N M, i z.val = y.val - (s (torsionProjection N p y)).val := by
  have h : p (s (torsionProjection N p y)).val = p y.val :=
    congrArg Subtype.val (split (torsionProjection N p y))
  obtain ⟨z, hz⟩ := exactness (y.val - (s (torsionProjection N p y)).val)
    (by rw [map_sub, h, sub_self])
  refine ⟨⟨z, ?_⟩, hz⟩
  change N • z = 0
  apply inj
  rw [map_nsmul, hz, smul_sub, show N • y.val = 0 from y.property,
    show N • (s (torsionProjection N p y)).val = 0 from (s _).property, sub_zero, map_zero]

noncomputable def sectionValue : killedBy N T →+ killedBy N M :=
  AddMonoidHom.mk' (fun y => Classical.choose (sectionValue_exists N i p inj exactness s split y))
    (by
      intro x y
      apply Subtype.ext
      apply inj
      have spec := fun t => Classical.choose_spec (sectionValue_exists N i p inj exactness s split t)
      change i (Classical.choose (sectionValue_exists N i p inj exactness s split (x+y))).val =
        i ((Classical.choose (sectionValue_exists N i p inj exactness s split x)).val +
          (Classical.choose (sectionValue_exists N i p inj exactness s split y)).val)
      rw [spec (x+y), map_add i, spec x, spec y, map_add (torsionProjection N p), map_add s,
        AddSubgroup.coe_add, AddSubgroup.coe_add]
      abel)

theorem sectionValue_spec (y : killedBy N T) :
    i (sectionValue N i p inj exactness s split y).val =
      y.val - (s (torsionProjection N p y)).val :=
  Classical.choose_spec (sectionValue_exists N i p inj exactness s split y)

theorem sectionValue_kernel (hker : ∀ z, p (i z) = 0) (z : killedBy N M) :
    sectionValue N i p inj exactness s split (torsionProjection N i z) = z := by
  apply Subtype.ext
  apply inj
  have hz : torsionProjection N p (torsionProjection N i z) = 0 := Subtype.ext (hker z.val)
  rw [sectionValue_spec, hz, map_zero, AddSubgroup.coe_zero, sub_zero]
  rfl

variable {Γ : Type} [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ M]
    [DistribMulAction Γ T]

theorem sectionValue_shift (P q : A) (hq : N • q = P) (base : ∀ g : Γ, g • P = P)
    (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
    (hi : ∀ (g : Γ) z, i (g • z) = g • i z)
    (hp : ∀ (g : Γ) y, p (g • y) = g • p y)
    (transport : ∀ (g : Γ) a, torsionTranslate N g (s a) - s (torsionTranslate N g a) =
      torsionProjection N i (e (torsionTranslate N g a) (divisionJump N P q hq base g)))
    (g : Γ) (y : killedBy N T) :
    sectionValue N i p inj exactness s split (torsionTranslate N g y) =
      torsionTranslate N g (sectionValue N i p inj exactness s split y) +
      e (torsionProjection N p (torsionTranslate N g y)) (divisionJump N P q hq base g) := by
  have comm : torsionProjection N p (torsionTranslate N g y) =
      torsionTranslate N g (torsionProjection N p y) := Subtype.ext (hp g y.val)
  have diff : g • (s (torsionProjection N p y)).val -
      (s (torsionTranslate N g (torsionProjection N p y))).val =
      i (e (torsionTranslate N g (torsionProjection N p y)) (divisionJump N P q hq base g)).val :=
    congrArg Subtype.val (transport g (torsionProjection N p y))
  apply Subtype.ext
  apply inj
  rw [sectionValue_spec, comm, AddSubgroup.coe_add, map_add, ← diff]
  change g • y.val - _ = i (g • (sectionValue N i p inj exactness s split y).val) + _
  rw [hi, sectionValue_spec, smul_sub]
  abel

end Q484.Height
