import Q484.Geometry.UniversalStatement
import Q484.TangentBase.Dual

namespace Q484.Geometry
open Filter Topology
noncomputable section
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

private def dualOfRule {R L : Type} [CommRing R] [Field L]
    (b : R →+* L) (D : R → L)
    (ha : ∀ a c, D (a+c) = D a + D c)
    (hm : ∀ a c, D (a*c) = b a * D c + b c * D a) : R →+* DualNumber L where
  toFun a := (b a, D a)
  map_zero' := TrivSqZeroExt.ext (map_zero b) (by
    change D 0 = 0
    have h := ha 0 0
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (D 0)).trans h).symm)
  map_one' := TrivSqZeroExt.ext (map_one b) (by
    change D 1 = 0
    have h := hm 1 1
    rw [one_mul, map_one, one_mul] at h
    exact add_left_cancel ((add_zero (D 1)).trans h).symm)
  map_add' a c := TrivSqZeroExt.ext (map_add b a c) (ha a c)
  map_mul' a c := TrivSqZeroExt.ext (map_mul b a c)
    (show D (a*c) = b a * D c + D a * b c by rw [hm, mul_comm (D a)])

set_option maxHeartbeats 1300000 in
theorem VectorExtension.germDirection {K L : Type} [Field K]
    [NontriviallyNormedField L] [Algebra K L] {A : AbelianVariety K}
    (E : VectorExtension A) {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C)
    (g : Lie.localRing E.total E.origin →+* Germ (𝓝 (0 : Fin d → L)) L)
    (f : Lie.localRing E.total E.origin → (Fin d → L) → L)
    (hrep : ∀ a, (↑(f a) : Germ (𝓝 (0 : Fin d → L)) L) = g a)
    (hz : ∀ a, f a 0 = algebraMap K L (Lie.augmentation E.total E.origin a))
    (hd : ∀ a, DifferentiableAt L (f a) 0)
    (hpar : HasFDerivAt (fun z i => f (C.germ i) z)
      (ContinuousLinearMap.id L (Fin d → L)) 0)
    (hconstants : ∀ k, g (Lie.constants E.total E.origin k) =
      (↑(fun _ : Fin d → L => algebraMap K L k) : Germ (𝓝 (0 : Fin d → L)) L))
    (v : lieSpace E.total E.origin) (a : Lie.localRing E.total E.origin) :
    fderiv L (f a) 0 (fun i => algebraMap K L (Lie.eval E.total E.origin v (C.germ i))) =
      algebraMap K L (Lie.eval E.total E.origin v a) := by
  let w := fun i => algebraMap K L (Lie.eval E.total E.origin v (C.germ i))
  let b := (algebraMap K L).comp (Lie.augmentation E.total E.origin)
  let D : Derivation K (Lie.localRing E.total E.origin) K := v
  let φ := dualOfRule b (fun c => fderiv L (f c) 0 w) (by
    intro c e
    have he : f (c + e) =ᶠ[𝓝 0] f c + f e := by
      apply Germ.coe_eq.mp
      rw [hrep, map_add, ← hrep, ← hrep]
      rfl
    rw [he.fderiv_eq, fderiv_add (hd c) (hd e)]
    rfl) (by
    intro c e
    have he : f (c * e) =ᶠ[𝓝 0] f c * f e := by
      apply Germ.coe_eq.mp
      rw [hrep, map_mul, ← hrep, ← hrep]
      rfl
    rw [he.fderiv_eq, fderiv_mul (hd c) (hd e)]
    simp [b, hz])
  let ψ := dualOfRule b (fun c => algebraMap K L (D c)) (by
    intro c e
    rw [map_add, map_add]) (by
    intro c e
    rw [D.leibniz]
    change algebraMap K L (Lie.augmentation E.total E.origin c * D e +
      Lie.augmentation E.total E.origin e * D c) = _
    rw [map_add, map_mul, map_mul]
    rfl)
  have h : φ = ψ := by
    refine Q484.TangentBase.dual_ext C.germ good.2 φ ψ (fun _ => rfl) ?_
      (fun _ => rfl) ?_ ?_
    · intro k
      apply TrivSqZeroExt.ext
      · exact congrArg (algebraMap K L) (Lie.augmentation_constants E.total E.origin k)
      · have he : f (Lie.constants E.total E.origin k) =ᶠ[𝓝 0]
            fun _ => algebraMap K L k := Germ.coe_eq.mp ((hrep _).trans (hconstants k))
        change fderiv L (f (Lie.constants E.total E.origin k)) 0 w = 0
        rw [he.fderiv_eq]
        simp
    · intro k
      apply TrivSqZeroExt.ext
      · exact congrArg (algebraMap K L) (Lie.augmentation_constants E.total E.origin k)
      · exact (congrArg (algebraMap K L) (D.map_algebraMap k)).trans (map_zero _)
    · intro i
      let q := (ContinuousLinearMap.proj i : (Fin d → L) →L[L] L)
      exact congrArg (fun T : (Fin d → L) →L[L] L => T w)
        (q.hasFDerivAt.comp 0 hpar).fderiv
  exact congrArg (fun u : Lie.localRing E.total E.origin →+* DualNumber L => (u a).snd) h

end
end Q484.Geometry
