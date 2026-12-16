import Mathlib

namespace Q484.Curve

variable {F R L : Type*} [Field F] [CommRing R] [NontriviallyNormedField L]
    [Algebra F R] [Algebra F L]

theorem analyticArcDerivative (x : L → R →ₐ[F] L)
    (ha : ∀ a, AnalyticAt L (fun z => x z a) 0) :
    letI : Algebra R L := (x 0).toRingHom.toAlgebra
    ∃ D : Derivation F R L, ∀ t, D t = deriv (fun z => x z t) 0 := by
  letI : Algebra R L := (x 0).toRingHom.toAlgebra
  let d := fun a => deriv (fun z => x z a) 0
  have hd (a : R) : HasDerivAt (fun z => x z a) (d a) 0 :=
    (ha a).differentiableAt.hasDerivAt
  have hm (a b : R) : d (a*b) = a • d b + b • d a := by
    change deriv (fun z => x z (a*b)) 0 = x 0 a * d b + x 0 b * d a
    simp only [map_mul]
    exact ((hd a).mul (hd b)).deriv.trans (by ring)
  let f : R →ₗ[F] L :=
    { toFun := d
      map_add' := by
        intro a b
        change deriv (fun z => x z (a+b)) 0 = d a + d b
        simp only [map_add]
        exact ((hd a).add (hd b)).deriv
      map_smul' := by
        intro c a
        change d (c • a) = c • d a
        have hz : d (algebraMap F R c) = 0 := by
          unfold d
          simp only [AlgHom.commutes]
          exact (hasDerivAt_const (0 : L) (algebraMap F L c)).deriv
        rw [Algebra.smul_def, hm, hz, smul_zero, add_zero]
        change x 0 (algebraMap F R c) * d a = c • d a
        rw [AlgHom.commutes,Algebra.smul_def] }
  exact ⟨Derivation.mk' f hm, fun _ => rfl⟩

end Q484.Curve
