import Q484.Signed.KummerActualPlaces

namespace Q484.Signed
open WeierstrassCurve.Affine
noncomputable section

variable (p : ℕ) [Fact p.Prime]
local notation "Kp" => ℚ_[p]
local notation "Lp" => AlgebraicClosure Kp
local notation "Dp" => (Lp ≃ₐ[Kp] Lp)

def kummerPadicAction : Dp →* (Lp ≃ₐ[ℚ] Lp) where
  toFun g := g.restrictScalars ℚ
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

private theorem padic_of_fixed (x : Lp) (hx : ∀ g : Dp, g x = x) :
    ∃ u : Kp, algebraMap Kp Lp u = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField Kp Lp),
    IntermediateField.mem_fixedField_iff]
  exact fun g _ => hx g

variable (E : WeierstrassCurve.Affine ℚ) [DecidableEq ℚ_[p]] [DecidableEq (AlgebraicClosure ℚ_[p])]

def kummerPadicPoint : Point (E.baseChange Kp) →+ Point (E.baseChange Lp) :=
  Point.map (W' := E) (IsScalarTower.toAlgHom ℚ Kp Lp)

theorem kummerPadicFixed :
    letI := kummerLocalAction E (kummerPadicAction p)
    ∀ x : Point (E.baseChange Lp), (∀ g : Dp, g • x = x) →
      x ∈ (kummerPadicPoint p E).range := by
  letI := kummerLocalAction E (kummerPadicAction p)
  intro z h
  cases z with
  | zero => exact ⟨0, rfl⟩
  | some x y hp =>
    have xy (g : Dp) : g x = x ∧ g y = y := by
      have he := h g
      change Point.map (W' := E) (kummerPadicAction p g).toAlgHom
        (Point.some x y hp) = Point.some x y hp at he
      rw [Point.map_some, Point.some.injEq] at he
      exact he
    obtain ⟨u, rfl⟩ := padic_of_fixed p x (fun g => (xy g).1)
    obtain ⟨v, rfl⟩ := padic_of_fixed p y (fun g => (xy g).2)
    exact ⟨.some u v ((E.baseChange_nonsingular
      (IsScalarTower.toAlgHom ℚ Kp Lp).injective u v).mp hp), rfl⟩

theorem kummerPadicPoint_injective : Function.Injective (kummerPadicPoint p E) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · contradiction
  · contradiction
  · unfold kummerPadicPoint at he
    rw [Point.map_some, Point.map_some, Point.some.injEq] at he
    rw [Point.some.injEq]
    exact ⟨(IsScalarTower.toAlgHom ℚ Kp Lp).injective he.1,
      (IsScalarTower.toAlgHom ℚ Kp Lp).injective he.2⟩

theorem kummerPadicPoint_range :
    letI := kummerLocalAction E (kummerPadicAction p)
    ∀ x : Point (E.baseChange Lp), x ∈ (kummerPadicPoint p E).range ↔
      ∀ g : Dp, g • x = x := by
  letI := kummerLocalAction E (kummerPadicAction p)
  intro x
  refine ⟨?_, kummerPadicFixed p E x⟩
  rintro ⟨z, rfl⟩ g
  cases z with
  | zero => rfl
  | some u v h =>
    change Point.map (W' := E) (kummerPadicAction p g).toAlgHom
      (kummerPadicPoint p E (Point.some u v h)) = kummerPadicPoint p E (Point.some u v h)
    unfold kummerPadicPoint
    rw [Point.map_some, Point.map_some, Point.some.injEq]
    exact ⟨g.commutes u, g.commutes v⟩

end
end Q484.Signed
