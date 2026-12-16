import Q484.Height.VectorTorsion

namespace Q484.Height

variable {T E A : Type*} [AddCommGroup T] [AddCommGroup E] [AddCommGroup A]
  (N : ℕ) (i : T →+ E) (p : E →+ A)

/-- Subtract one torsion lift for each point of the actual image. -/
theorem mixed_torsion_embedding (hi : Function.Injective i)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y) :
    ∃ f : killedBy N E → killedBy N A × killedBy N T,
      Function.Injective f ∧ ∀ y, (f y).1 = torsionProjection N p y := by
  classical
  let lift : killedBy N A → killedBy N E := Function.invFun (torsionProjection N p)
  have hl (y : killedBy N E) :
      torsionProjection N p (lift (torsionProjection N p y)) = torsionProjection N p y :=
    Function.invFun_eq ⟨y, rfl⟩
  have residual (y : killedBy N E) : ∃ t : killedBy N T,
      torsionProjection N i t = y - lift (torsionProjection N p y) := by
    let d := y - lift (torsionProjection N p y)
    have hd : torsionProjection N p d = 0 := by
      unfold d
      rw [map_sub, hl, sub_self]
    obtain ⟨z, hz⟩ := (exactness d.val).mp (congrArg Subtype.val hd)
    refine ⟨⟨z, ?_⟩, Subtype.ext hz⟩
    change N • z = 0
    apply hi
    rw [map_nsmul, hz, map_zero]
    exact d.property
  choose t ht using residual
  refine ⟨fun y => (torsionProjection N p y, t y), ?_, fun _ => rfl⟩
  intro x y h
  have hp : torsionProjection N p x = torsionProjection N p y := congrArg Prod.fst h
  have he : t x = t y := congrArg Prod.snd h
  have hx := ht x
  rw [he, ht y, hp] at hx
  simp only [sub_eq_add_neg] at hx
  exact add_right_cancel hx.symm

theorem finite_mixed_torsion (hi : Function.Injective i)
    (exactness : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    [Finite (killedBy N T)] [Finite (killedBy N A)] : Finite (killedBy N E) := by
  obtain ⟨f, hf, _⟩ := mixed_torsion_embedding N i p hi exactness
  exact Finite.of_injective f hf

end Q484.Height
