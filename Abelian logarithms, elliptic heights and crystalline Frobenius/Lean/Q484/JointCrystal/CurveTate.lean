import Q484.JointCrystal.CurveTateFinite
import Q484.JointCrystal.CurveTateEntry

namespace Q484.JointCrystal
open Q484.Height
noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : WeierstrassCurve.Affine K} (d : CurveBetti E L)
attribute [local instance] primeFact weierstrassAction

theorem CurveBetti.tateExists (g : L ≃ₐ[K] L) (p : Nat.Primes) :
    ∃ B : Mat2 ℤ_[p.val], ∀ n : ℕ, (PadicInt.toZModPow n).mapMatrix B =
      d.finiteMatrix (p.val^n) (pow_ne_zero _ p.property.ne_zero) g := by
  have h (i j : Fin 2) := tateEntry (p := p.val)
    (fun n => d.finiteMatrix (p.val^n) (pow_ne_zero _ p.property.ne_zero) g i j)
    (fun m n h => congrArg (fun M : Mat2 (ZMod (p.val^m)) => M i j)
      (d.finiteReduce (pow_ne_zero _ p.property.ne_zero)
        (pow_ne_zero _ p.property.ne_zero) (pow_dvd_pow p.val h) g))
  choose a ha using h
  refine ⟨Matrix.of a,?_⟩
  intro n
  apply Matrix.ext
  intro i j
  exact ha i j n

def CurveBetti.tateMatrix (g : L ≃ₐ[K] L) (p : Nat.Primes) :=
  (d.tateExists g p).choose

theorem CurveBetti.tateSpec (g : L ≃ₐ[K] L) (p : Nat.Primes) (n : ℕ) :
    (PadicInt.toZModPow n).mapMatrix (d.tateMatrix g p) =
      d.finiteMatrix (p.val^n) (pow_ne_zero _ p.property.ne_zero) g :=
  (d.tateExists g p).choose_spec n

private theorem tateExt (p : Nat.Primes) (A B : Mat2 ℤ_[p.val])
    (h : ∀ n : ℕ, (PadicInt.toZModPow n).mapMatrix A = (PadicInt.toZModPow n).mapMatrix B) :
    A = B := by
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  exact congrArg (fun M : Mat2 (ZMod (p.val^n)) => M i j) (h n)

def CurveBetti.tateHom (p : Nat.Primes) : (L ≃ₐ[K] L) →* Mat2 ℤ_[p.val] where
  toFun g := d.tateMatrix g p
  map_one' := by
    apply tateExt p
    intro n
    rw [d.tateSpec,map_one]
    exact pureBlock_one _ _ _ (Γ := L ≃ₐ[K] L)
  map_mul' g h := by
    apply tateExt p
    intro n
    rw [map_mul,d.tateSpec,d.tateSpec,d.tateSpec,d.finiteMul]

def CurveBetti.tate : (L ≃ₐ[K] L) →* (∀ p : Nat.Primes, (Mat2 ℤ_[p.val])ˣ) where
  toFun g p := ⟨d.tateHom p g, d.tateHom p g⁻¹,
    by rw [← map_mul,mul_inv_cancel,map_one], by rw [← map_mul,inv_mul_cancel,map_one]⟩
  map_one' := by
    funext p
    exact Units.ext (map_one (d.tateHom p))
  map_mul' g h := by
    funext p
    exact Units.ext (map_mul (d.tateHom p) g h)

theorem CurveBetti.tate_compare (p : Nat.Primes) (g : L ≃ₐ[K] L) (j : Fin 2) :
    ellipticColumn E p (d.basis p.val p.property.ne_zero) g
      (if j = 0 then (1,0) else (0,1)) =
      ((glReduction p.val (d.tate g p)).val 0 j,(glReduction p.val (d.tate g p)).val 1 j) := by
  have he : (glReduction p.val (d.tate g p)).val =
      d.finiteMatrix p.val p.property.ne_zero g := by
    let h : p.val ∣ p.val^1 := by simp
    rw [← d.finiteReduce p.property.ne_zero (pow_ne_zero 1 p.property.ne_zero) h g,
      ← d.tateSpec g p 1]
    apply Matrix.ext
    intro i l
    exact (tateOne (d.tateMatrix g p i l)).symm
  rw [he]
  let b := d.basis p.val p.property.ne_zero
  change ellipticColumn E p b g _ =
    (ellipticColumns E p b g 1 0 j, ellipticColumns E p b g 1 1 j)
  fin_cases j <;> simp [ellipticColumns, Matrix.one_apply]

end
end Q484.JointCrystal
