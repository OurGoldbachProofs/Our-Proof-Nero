import Mathlib

namespace Q484.Crystal

open Module

private theorem frob_transfer_dim {K F L T : Type*} [Field K] [Field F]
    [Field L] [Field T] [Algebra K L] [Algebra F T]
    (e : K ≃+* F) (d : L ≃+* T)
    (hd : ∀ a x, d (a • x) = e a • d x) :
    finrank K L = finrank F T := by
  letI : Algebra K F := e.toRingHom.toAlgebra
  letI : Algebra K T := ((algebraMap F T).comp e.toRingHom).toAlgebra
  haveI : IsScalarTower K F T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let D : L ≃ₗ[K] T := { d.toAddEquiv with
    map_smul' := fun a x => by
      change d (a • x) = a • d x
      rw [hd, Algebra.smul_def, Algebra.smul_def]
      rfl }
  let E : K ≃ₗ[K] F := (AlgEquiv.ofBijective (Algebra.ofId K F) e.bijective).toLinearEquiv
  have h : finrank K F = 1 := E.finrank_eq.symm.trans (Module.finrank_self K)
  rw [D.finrank_eq, ← finrank_mul_finrank K F T, h, one_mul]
theorem frob_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (hk : finrank (frobenius K p).fieldRange K = p) :
    finrank (frobenius L p).fieldRange L = p := by
  let F := (frobenius K p).fieldRange
  let T := (frobenius L p).fieldRange
  let e : K ≃+* F := RingEquiv.ofBijective (show K →+* F from { toFun := fun x => ⟨frobenius K p x, x, rfl⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun x y => Subtype.ext (map_mul (frobenius K p) x y), map_zero' := Subtype.ext (map_zero _), map_add' := fun x y => Subtype.ext (map_add (frobenius K p) x y) })
    ⟨fun _ _ h => (frobenius K p).injective (congrArg Subtype.val h),
      fun y => by obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  let d : L ≃+* T := RingEquiv.ofBijective (show L →+* T from { toFun := fun x => ⟨frobenius L p x, x, rfl⟩, map_one' := Subtype.ext (map_one _), map_mul' := fun x y => Subtype.ext (map_mul (frobenius L p) x y), map_zero' := Subtype.ext (map_zero _), map_add' := fun x y => Subtype.ext (map_add (frobenius L p) x y) })
    ⟨fun _ _ h => (frobenius L p).injective (congrArg Subtype.val h),
      fun y => by obtain ⟨x,hx⟩ := y.property; exact ⟨x,Subtype.ext hx⟩⟩
  let j : F →+* T := d.toRingHom.comp ((algebraMap K L).comp e.symm.toRingHom)
  let : Algebra F T := j.toAlgebra
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := ⟨fun a b c => by
    change ((a : K) * b) • c = (a : K) • b • c
    rw [mul_smul]⟩
  have : IsScalarTower F T L := by
    constructor
    intro u v w
    obtain ⟨x,rfl⟩ := e.surjective u
    change ((algebraMap K L (e.symm (e x))) ^ p * (v : L)) * w =
      (x ^ p) • ((v : L) * w)
    rw [Algebra.smul_def, map_pow, e.symm_apply_apply, mul_assoc]
  have he : finrank K L = finrank F T := by
    apply frob_transfer_dim e d
    intro a x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change _ = d (algebraMap K L (e.symm (e a))) * d x
    rw [e.symm_apply_apply]
  have h := (finrank_mul_finrank F T L).trans (finrank_mul_finrank F K L).symm
  change finrank F K = p at hk
  rw [← he, hk, mul_comm p] at h
  exact Nat.eq_of_mul_eq_mul_left (finrank_pos (R := K) (M := L)) h

end Q484.Crystal


