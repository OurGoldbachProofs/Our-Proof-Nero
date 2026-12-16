import Mathlib

namespace Q484.Curve

variable {k R F : Type*} [Field k] [CommRing R] [IsDomain R] [Field F]
    [Algebra k R] [Algebra R F] [IsFractionRing R F] [Algebra k F] [IsScalarTower k R F]

theorem stollDVRDerivation (δ : Derivation k F F) (π : R)
    (hπ : δ (algebraMap R F π) ≠ 0)
    (h : ∀ r : R, ∃ y : R,
      δ (algebraMap R F r) = δ (algebraMap R F π) * algebraMap R F y) :
    ∃ D : Derivation k R R, D π = 1 ∧ ∀ r : R,
      δ (algebraMap R F r) = δ (algebraMap R F π) * algebraMap R F (D r) := by
  choose d hd using h
  have inj : Function.Injective (fun y : R => δ (algebraMap R F π) * algebraMap R F y) :=
    fun _ _ e => IsFractionRing.injective R F (mul_left_cancel₀ hπ e)
  let f : R →ₗ[k] R :=
    { toFun := d
      map_add' := by
        intro a b
        apply inj
        dsimp only
        rw [← hd,map_add,map_add,hd a,hd b,map_add,mul_add]
      map_smul' := by
        intro c a
        change d (c • a) = c • d a
        apply inj
        dsimp only
        have hs (z : R) : algebraMap R F (c • z) = c • algebraMap R F z :=
          map_smul (IsScalarTower.toAlgHom k R F) c z
        have hsδ (z : F) : δ (c • z) = c • δ z := δ.toLinearMap.map_smul c z
        rw [← hd,hs,hsδ,hd a,hs,mul_smul_comm] }
  have hm (a b : R) : f (a * b) = a • f b + b • f a := by
    change d (a*b) = a * d b + b * d a
    apply inj
    dsimp only
    rw [← hd,map_mul,δ.leibniz,hd a,hd b,map_add,map_mul,map_mul,smul_eq_mul,smul_eq_mul]
    ring
  refine ⟨Derivation.mk' f hm,?_,hd⟩
  change d π = 1
  apply inj
  dsimp only
  rw [← hd,map_one,mul_one]

end Q484.Curve
