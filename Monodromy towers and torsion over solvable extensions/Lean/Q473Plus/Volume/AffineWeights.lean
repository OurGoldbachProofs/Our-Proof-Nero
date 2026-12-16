import Q473Plus.Volume.AffineRegular

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Volume.Cartier

variable (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] [Algebra ℂ X.functionField]
    {U : X.Opens} [Nonempty U]

theorem weighted_affine_regular (hU : IsAffineOpen U) (s : Set Γ(X, U))
    [∀ f : s, Nonempty (X.basicOpen f.val)]
    (cover : U ≤ ⨆ f : s, X.basicOpen f.val)
    (a : X.functionFieldˣ) (b : s → X.functionFieldˣ)
    (w : ∀ f : s, Γ(X, X.basicOpen f.val)ˣ)
    (hw : ∀ f : s, (↑(b f) : X.functionField) *
      X.germToFunctionField (X.basicOpen f.val) (w f) = ↑a)
    (z : X.functionField) :
    (∃ y : Γ(X, U), z = ↑a * X.germToFunctionField U y) ↔
      ∀ f : s, ∃ y : Γ(X, X.basicOpen f.val),
        z = ↑(b f) * X.germToFunctionField (X.basicOpen f.val) y := by
  have aux : (∃ y : Γ(X, U), z = ↑a * X.germToFunctionField U y) ↔
      ∃ y : Γ(X, U), z / ↑a = X.germToFunctionField U y := by
    apply exists_congr
    intro y
    rw [div_eq_iff a.ne_zero, mul_comm]
  rw [aux, affine_regular X hU s cover]
  apply forall_congr'
  intro f
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨↑(w f) * y, ?_⟩
    rw [map_mul, ← mul_assoc, hw, mul_comm, ← div_eq_iff a.ne_zero]
    exact hy
  · rintro ⟨y, hy⟩
    refine ⟨↑((w f)⁻¹) * y, ?_⟩
    rw [div_eq_iff a.ne_zero, ← hw f, hy, map_mul]
    calc
      _ = ↑(b f) * X.germToFunctionField (X.basicOpen f.val) y *
          X.germToFunctionField (X.basicOpen f.val) (↑((w f)⁻¹) * ↑(w f)) := by
            rw [Units.inv_mul, map_one, mul_one]
      _ = _ := by rw [map_mul]; ring

end Q473Plus.Volume.Cartier
