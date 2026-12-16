import Q484.Curve.StollGeneratedOrders

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] (C : Over (Spec (.of k))) (x : fieldSource k ⟶ C)

noncomputable def stollParameterTangent
    (expand : Lie.localRing C x →ₐ[k] PowerSeries k)
    (res : ∀ a, PowerSeries.coeff 0 (expand a) = Lie.augmentation C x a) :
    lieSpace C x := by
  unfold lieSpace
  refine { toLinearMap := (PowerSeries.coeff 1).comp expand.toLinearMap
           map_one_eq_zero' := ?_
           leibniz' := ?_ }
  · change PowerSeries.coeff 1 (expand 1) = 0
    simp
  · intro a b
    change PowerSeries.coeff 1 (expand (a*b)) =
      Lie.augmentation C x a * PowerSeries.coeff 1 (expand b) +
      Lie.augmentation C x b * PowerSeries.coeff 1 (expand a)
    have e : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide
    rw [map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert (by decide),Finset.sum_singleton]
    simp only [res]
    ring

theorem stollParameterTangent_ne
    (expand : Lie.localRing C x →ₐ[k] PowerSeries k)
    (res : ∀ a, PowerSeries.coeff 0 (expand a) = Lie.augmentation C x a)
    (π : Lie.localRing C x) (param : expand π = PowerSeries.X) :
    stollParameterTangent C x expand res ≠ 0 := by
  intro h
  have eq := congrArg (fun v => Lie.eval C x v π) h
  change PowerSeries.coeff 1 (expand π) = 0 at eq
  simp [param] at eq

private theorem residueUnique {R : Type} [CommRing R] [IsLocalRing R]
    (u v : R →+* k) (i : k →+* R) (hu : ∀ z, u (i z) = z) (hv : ∀ z, v (i z) = z)
    (a : R) : u a = v a := by
  by_contra h
  have hab : IsUnit ((a - i (u a)) + (i (v a) - a)) := by
    rw [show a - i (u a) + (i (v a) - a) = i (v a - u a) by rw [map_sub]; abel]
    exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm h))).map i
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hab with h₁ | h₂
  · exact (h₁.map u).ne_zero (by rw [map_sub,hu,sub_self])
  · exact (h₂.map v).ne_zero (by rw [map_sub,hv,sub_self])

private theorem coeffConstant {R : Type} [CommRing R] [Algebra k R]
    (e : R →ₐ[k] PowerSeries k) (z : k) :
    PowerSeries.constantCoeff (e (algebraMap k R z)) = z := by
  rw [e.commutes]
  change PowerSeries.constantCoeff (PowerSeries.C z) = z
  simp

theorem stollExpansionResidue (expand : Lie.localRing C x →ₐ[k] PowerSeries k)
    (a : Lie.localRing C x) :
    PowerSeries.coeff 0 (expand a) = Lie.augmentation C x a := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  exact residueUnique (PowerSeries.constantCoeff.comp expand.toRingHom) (Lie.augmentation C x)
    (Lie.constants C x) (coeffConstant expand) (Lie.augmentation_constants C x) a

end Q484.Curve
