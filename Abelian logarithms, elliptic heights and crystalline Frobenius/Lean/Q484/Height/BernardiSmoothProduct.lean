import Mathlib

namespace Q484.Height
open WeierstrassCurve IsLocalRing

variable {R : Type*} [CommRing R] (W : WeierstrassCurve.Affine R)

def bernardiSumNum (x u : R) : R :=
  2*x*u*(x+u) + W.b₂*x*u + W.b₄*(x+u) + W.b₆

def bernardiProdNum (x u : R) : R :=
  x^2*u^2 - W.b₄*x*u - W.b₆*(x+u) - W.b₈

theorem bernardiSumNum_comm (x u : R) :
    bernardiSumNum W x u = bernardiSumNum W u x := by
  unfold bernardiSumNum
  ring

theorem bernardiProdNum_comm (x u : R) :
    bernardiProdNum W x u = bernardiProdNum W u x := by
  unfold bernardiProdNum
  ring

theorem bernardiSumNum_map {S : Type*} [CommRing S] (f : R →+* S) (x u : R) :
    f (bernardiSumNum W x u) = bernardiSumNum (W.map f) (f x) (f u) := by
  simp only [bernardiSumNum, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_pow, map_mul, map_ofNat]

theorem bernardiProdNum_map {S : Type*} [CommRing S] (f : R →+* S) (x u : R) :
    f (bernardiProdNum W x u) = bernardiProdNum (W.map f) (f x) (f u) := by
  simp only [bernardiProdNum, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, Affine.map, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
    map_add, map_sub, map_pow, map_mul, map_ofNat]

theorem bernardiSumNum_diag (x y : R) :
    (2*y + W.a₁*x + W.a₃)^2 - bernardiSumNum W x x =
      4*(y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
  unfold bernardiSumNum WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  ring

theorem bernardiProdNum_diag (x y : R) :
    (W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄))^2 -
      W.a₁*(W.a₁*y - (3*x^2 + 2*W.a₂*x + W.a₄))*(2*y + W.a₁*x + W.a₃) -
      (W.a₂+2*x)*(2*y + W.a₁*x + W.a₃)^2 - bernardiProdNum W x x =
      -(W.a₁^2 + 4*W.a₂ + 8*x)*
        (y^2 + W.a₁*x*y + W.a₃*y - (x^3 + W.a₂*x^2 + W.a₄*x + W.a₆)) := by
  unfold bernardiProdNum WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

theorem bernardiSmoothProduct_diag [IsDomain R] {x y : R} (smooth : W.Nonsingular x y) :
    bernardiSumNum W x x ≠ 0 ∨ bernardiProdNum W x x ≠ 0 := by
  obtain ⟨eqn, grad⟩ := (W.nonsingular_iff' x y).mp smooth
  rw [Affine.equation_iff'] at eqn
  by_cases hs : bernardiSumNum W x x = 0
  · right
    intro ht
    have s := bernardiSumNum_diag W x y
    rw [hs, sub_zero, eqn, mul_zero] at s
    have hy := sq_eq_zero_iff.mp s
    have t := bernardiProdNum_diag W x y
    rw [ht, eqn, hy] at t
    simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at t
    exact (grad.resolve_right (not_not.mpr hy)) (sq_eq_zero_iff.mp t)
  · exact Or.inl hs

theorem bernardiSmoothProduct [IsLocalRing R] {x y u : R}
    (smooth : (W.map (residue R)).Nonsingular (residue R x) (residue R y))
    (same : residue R x = residue R u) :
    IsUnit (bernardiSumNum W x u) ∨ IsUnit (bernardiProdNum W x u) := by
  have h := bernardiSmoothProduct_diag (W.map (residue R)) smooth
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← IsLocalRing.residue_ne_zero_iff_isUnit]
  rw [bernardiSumNum_map, bernardiProdNum_map, ← same]
  exact h

end Q484.Height
