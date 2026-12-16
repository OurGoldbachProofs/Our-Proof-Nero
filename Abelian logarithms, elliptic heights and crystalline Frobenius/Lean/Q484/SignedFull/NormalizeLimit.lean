import Q484.SignedFull.Normalize
namespace Q484.Signed
open PowerSeries Filter
open scoped Matrix Topology
variable {L : Type*} [Field L]

noncomputable def sprungApprox (p : ℕ) (a : L) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (PowerSeries L) :=
  sprungFinite p a n * (((!![a, (p : L); -1, 0])⁻¹)^(n+1)).map C

theorem sprungApprox_zero (p : ℕ) (a : L) (n : ℕ) (i j : Fin 2) :
    coeff 0 (sprungApprox p a n i j) =
      ((sprungFinite p a n).map constantCoeff * ((!![a, (p : L); -1, 0])⁻¹)^(n+1)) i j := by
  simp [sprungApprox, Matrix.mul_apply, Fin.sum_univ_two, coeff_zero_eq_constantCoeff]

theorem sprung_limit [TopologicalSpace L] [T2Space L]
    {K : Type*} [Field K] [CharZero K] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (a : ℤ) (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (roots : Fin 2 → L)
    (limit : ∀ k i j, Tendsto (fun n => coeff k (sprungApprox p (a : L) n i j))
      atTop (𝓝 (coeff k (H i j)))) :
    ∀ j, (fun i => constantCoeff (sprungColumns H roots i j)) =
      (!![0, 1; -1, -(algebraMap K L (a : K))] *
        (!![algebraMap K L (a : K), algebraMap K L (p : K); -1, 0])⁻¹) *ᵥ ![1, -(roots j)⁻¹] := by
  have hp : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp' := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hp
  rw [map_natCast] at hp'
  simp only [map_intCast, map_natCast]
  apply sprungColumns_zero p (a : L) hp' H roots
  intro i j
  have h := limit 0 i j
  simp only [sprungApprox_zero] at h
  simpa only [coeff_zero_eq_constantCoeff] using h

end Q484.Signed
