import Q484.SignedFull.Projection
import Q484.Signed.RootConstant

namespace Q484.Signed
open PowerSeries Filter
open scoped Matrix Topology

variable {L : Type*} [Field L]

noncomputable def sprungFinite (p : ℕ) (a : L) :
    ℕ → Matrix (Fin 2) (Fin 2) (PowerSeries L)
  | 0 => !![0, 1; -1, -C a]
  | n+1 => sprungFinite p a n *
      !![C a, ∑ j ∈ Finset.range p, (1 + X)^((p^n)*j); -1, 0]

theorem sprungFinite_zero (p : ℕ) (a : L) (n : ℕ) :
    (sprungFinite p a n).map constantCoeff =
      !![0, 1; -1, -a] * (!![a, (p : L); -1, 0])^n := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sprungFinite]
  | succ n ih =>
    rw [sprungFinite, pow_succ, ← Matrix.mul_assoc, ← ih]
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, map_sum]

theorem sprungFinite_normalized (p : ℕ) (a : L) (hp : (p : L) ≠ 0) (n : ℕ) :
    (sprungFinite p a n).map constantCoeff * ((!![a, (p : L); -1, 0])⁻¹)^(n+1) =
      !![0, 1; -1, -a] * (!![a, (p : L); -1, 0])⁻¹ := by
  let M : Matrix (Fin 2) (Fin 2) L := !![a, (p : L); -1, 0]
  have h : IsUnit M.det := by simp [M, Matrix.det_fin_two, hp]
  have cancel (k : ℕ) : M^k * (M⁻¹)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ' M⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc M,
        Matrix.mul_nonsing_inv M h, one_mul, ih]
  rw [sprungFinite_zero]
  change !![0, 1; -1, -a] * M^n * (M⁻¹)^(n+1) = _
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_assoc _ (M^n), cancel, mul_one]

noncomputable def sprungColumns (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (roots : Fin 2 → L) : Matrix (Fin 2) (Fin 2) (PowerSeries L) :=
  Matrix.of fun i j => H i 0 + H i 1 * C (-(roots j)⁻¹)

theorem sprungColumns_zero [TopologicalSpace L] [T2Space L] (p : ℕ) (a : L)
    (hp : (p : L) ≠ 0) (H : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    (roots : Fin 2 → L)
    (limit : ∀ i j, Tendsto (fun n => ((sprungFinite p a n).map constantCoeff *
      ((!![a, (p : L); -1, 0])⁻¹)^(n+1)) i j) atTop (𝓝 (constantCoeff (H i j)))) :
    ∀ j, (fun i => constantCoeff (sprungColumns H roots i j)) =
      (!![0, 1; -1, -a] * (!![a, (p : L); -1, 0])⁻¹) *ᵥ ![1, -(roots j)⁻¹] := by
  have he (i j : Fin 2) : constantCoeff (H i j) =
      (!![0, 1; -1, -a] * (!![a, (p : L); -1, 0])⁻¹) i j := by
    apply tendsto_nhds_unique (limit i j)
    simp only [sprungFinite_normalized p a hp]
    exact tendsto_const_nhds
  intro j
  funext i
  simp [sprungColumns, Matrix.mulVec, dotProduct, Fin.sum_univ_two, he]

end Q484.Signed
