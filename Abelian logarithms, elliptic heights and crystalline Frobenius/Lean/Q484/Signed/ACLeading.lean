import Q484.Signed.RootAction
import Q484.Signed.Integration
import Q484.Signed.Vector

namespace Q484.Signed
open PowerSeries
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem signed_paired_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι → L) (H : Sym2 ι → L) (t α β u v : K) (s x y : L)
    (hu : u ≠ 0) (hβ : β ≠ 0)
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c) :
    s * (algebraMap K L u * x + algebraMap K L v * y) =
      s * (algebraMap K L u * signedRegulator q H t (signedSlope α β u v)) := by
  rw [← pair]
  have hu' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hu
  have hβ' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hβ
  simp only [signedSlope, map_div₀, map_sub]
  field_simp
  ring

theorem signed_ac_leading (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (Y : Fin 2 → PowerSeries L) (n : ℕ) (p a s x y : L) (r : Fin 2 → L)
    (hp : p ≠ 0) (hr : ∀ j, p * r j ^ 2 - a * r j + 1 = 0)
    (ha : ∀ j, constantCoeff (A 0 j) = -(r j ^ 2))
    (hb : ∀ j, constantCoeff (A 1 j) = p * r j ^ 3)
    (lead : ∀ j, coeff n (Y j) = s * ((1 - r j) ^ 2 * (x + r j * y))) :
    signedRowCoeff n Y =
      ![s * ((p - (a - 1)^2) * x + (2 - a) * y),
        s * ((2 - a) * x + ((1 - p) / p) * y)] ᵥ* A.map constantCoeff := by
  funext j
  simp only [signedRowCoeff, lead, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← signed_root_action p a (r j) x y hp (hr j)]
  ring

end Q484.Signed
