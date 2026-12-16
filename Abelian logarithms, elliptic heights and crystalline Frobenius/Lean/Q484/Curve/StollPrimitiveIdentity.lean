import Q484.Curve.StollDivisorOrders
import Q484.Curve.StollRegularDiagonal

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField
variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]

theorem stollPrimitiveIdentity
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (R : Pts →₀ ℤ) (a : Pts → Fˣ)
    (germ : ∀ x : Pts, stollSections C π irr R →ₗ[k] stollStalk C x)
    (rel : ∀ x w, algebraMap (stollStalk C x) F (germ x w) = (a x).val * w.val)
    {n : ℕ} (z : Fin n → F) (hz : ∀ i, z i ∈ stollSections C π irr R)
    (x : Pts) (u : Fin n → stollStalk C x)
    (hu : ∀ j, algebraMap (stollStalk C x) F (u j) = (a x).val * z j)
    (expand : stollStalk C x →ₐ[k] PowerSeries k)
    (c : ℕ → Fin n → k) (hc : c 0 = 0)
    (hd : ∀ i j, PowerSeries.coeff i (expand (u j)) = differentialCoeffs c i j) :
    stollSectionPrimitive (stollDiagonalPull (stollSections C π irr R) z hz)
      (expand.toLinearMap.comp (germ x)) = c := by
  funext i
  cases i with
  | zero => exact hc.symm
  | succ i =>
    have h (j : Fin n) := stollRegularDiagonal_germ C π irr R a germ rel z hz x j (u j) (hu j)
    have coeff : (fun j => PowerSeries.coeff i (expand
        (germ x (stollDiagonalPull (stollSections C π irr R) z hz (LinearMap.proj j))))) =
        differentialCoeffs c i := by
      funext j
      rw [h j,hd]
    change ((i+1 : ℕ) : k)⁻¹ • (fun j => PowerSeries.coeff i (expand
        (germ x (stollDiagonalPull (stollSections C π irr R) z hz (LinearMap.proj j))))) = c (i+1)
    rw [coeff]
    change ((i+1 : ℕ) : k)⁻¹ • ((i+1) • c (i+1)) = c (i+1)
    rw [← Nat.cast_smul_eq_nsmul k,inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i))]

end Q484.Curve
