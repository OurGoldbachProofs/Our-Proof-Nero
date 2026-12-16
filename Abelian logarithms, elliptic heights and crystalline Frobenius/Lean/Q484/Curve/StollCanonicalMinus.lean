import Q484.Curve.StollSectionMultiply
import Q484.Curve.DVROrders

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry TopologicalSpace Module
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private theorem stollPowerOrder {k R : Type} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] {p : R} (irr : Irreducible p)
    (expand : R →ₐ[k] PowerSeries k) (param : expand p = PowerSeries.X)
    (u : Rˣ) (m n : ℕ) : p ^ m ∣ u.val * p ^ n ↔ m ≤ n := by
  constructor
  · intro h
    by_contra! lt
    have hz := (dvr_vanishing_iff irr expand param _ _).mp h n lt
    rw [map_mul,map_pow,param,PowerSeries.coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff] at hz
    exact ((u.isUnit.map expand).map PowerSeries.constantCoeff).ne_zero hz
  · exact fun h => dvd_mul_of_dvd_right (pow_dvd_pow p h) _

private theorem stollGermOrder {k R L : Type} [Field k] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra k R] [Field L] [Algebra R L] [IsFractionRing R L]
    {p : R} (irr : Irreducible p) (expand : R →ₐ[k] PowerSeries k)
    (param : expand p = PowerSeries.X) (a r : Lˣ) (b : R)
    (rel : algebraMap R L b = a.val * r.val)
    (m : ℕ) (d K : ℤ) (hd : d = (m : ℤ)) (ord : stollOrd irr a = K) :
    p ^ m ∣ b ↔ d ≤ K + stollOrd irr r := by
  have hb : b ≠ 0 := by
    intro h
    exact mul_ne_zero a.ne_zero r.ne_zero (rel.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb irr
  have eq := stollOrd_normalized irr u n (a*r) (by rw [← hu]; exact rel.symm)
  rw [stollOrd_mul,ord] at eq
  rw [hu,stollPowerOrder irr expand param]
  omega

variable {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]


variable [Algebra k C.left.functionField] [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), Algebra k (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (K : (fieldSource k ⟶ C) →₀ ℤ) (G : Submodule k (PowerSeries k)) (E : G ≃ₗ[k] stollSections C π irr K)
    (expand : ∀ x : (fieldSource k ⟶ C), stollStalk C x →ₐ[k] PowerSeries k)
    (param : ∀ x, expand x (π x) = PowerSeries.X)
    (germ : ∀ x : (fieldSource k ⟶ C), G →ₗ[k] stollStalk C x) (jet : (fieldSource k ⟶ C) → G →ₗ[k] PowerSeries k)
    (compat : ∀ x w, jet x w = expand x (germ x w))
    (a : (fieldSource k ⟶ C) → C.left.functionFieldˣ)
    (relation : ∀ x w, algebraMap (stollStalk C x) C.left.functionField (germ x w) = (a x).val * (E w).val)
    (ord : ∀ x, stollPrincipal C hxC π irr (a x) x = K x)
    (D : (fieldSource k ⟶ C) → ℕ) (d : (fieldSource k ⟶ C) →₀ ℤ) (hd : ∀ x, d x = (D x : ℤ))

include param compat relation ord hd

theorem stollCanonicalMinus (w : G) :
    w.val ∈ canonicalMinus G jet D ↔ (E w).val ∈ stollSections C π irr (K-d) := by
  by_cases hz : w = 0
  · subst w
    rw [E.map_zero]
    exact iff_of_true ((canonicalMinus G jet D).zero_mem) ((stollSections C π irr (K-d)).zero_mem)
  have hn : (E w).val ≠ 0 := by
    intro h
    exact hz (E.injective ((Subtype.ext h : E w = 0).trans E.map_zero.symm))
  let r := Units.mk0 (E w).val hn
  have mem : w.val ∈ canonicalMinus G jet D ↔ ∀ x, π x ^ D x ∣ germ x w := by
    constructor
    · rintro ⟨_,h⟩ x
      rw [dvr_vanishing_iff (irr x) (expand x) (param x),← compat]
      exact h x
    · intro h
      refine ⟨w.property,fun x => ?_⟩
      rw [compat]
      exact (dvr_vanishing_iff (irr x) (expand x) (param x) _ _).mp (h x)
  refine mem.trans ?_
  refine Iff.trans ?_ (stollSections_sub_mem C hxC π irr K d r).symm
  apply forall_congr'
  intro x
  exact stollGermOrder (irr x) (expand x) (param x) (a x) r (germ x w)
    (relation x w) (D x) (d x) (K x) (hd x) (ord x)

end Q484.Curve



