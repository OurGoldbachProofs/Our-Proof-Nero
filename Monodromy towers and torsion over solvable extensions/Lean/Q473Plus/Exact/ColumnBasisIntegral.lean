import Q473Plus.Exact.QuotientPresentation

namespace Q473Plus.Exact
open Matrix Module

variable {p m : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem columnDiagonalInverse (e : ι → ℤ) :
    diagonal (fun i => (p : ℚ_[p]) ^ e i) *
      diagonal (fun i => (p : ℚ_[p]) ^ (-e i)) = 1 := by
  rw [diagonal_mul_diagonal]
  have he : (fun i => (p : ℚ_[p]) ^ e i * (p : ℚ_[p]) ^ (-e i)) =
      (fun _ : ι => (1 : ℚ_[p])) := by
    funext i
    rw [← zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by
      exact_mod_cast (Fact.out : Nat.Prime p).ne_zero),add_neg_cancel,zpow_zero]
  rw [he, diagonal_one]

theorem columnBasis_integral (S : Submodule ℤ_[p] (Fin m → ℤ_[p]))
    (hr : finrank ℤ_[p] S = finrank ℤ_[p] (Fin m → ℤ_[p])) :
    ∃ B V : Matrix (Fin m) (Fin m) ℚ_[p], B * V = 1 ∧
      S.map integralInclusion = columnLattice B := by
  obtain ⟨b,e,hs⟩ := integralSmithBasis S hr
  let t := Pi.basisFun ℤ_[p] (Fin m)
  let f := (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (m := Fin m)
  have hu : f (t.toMatrix b) * f (b.toMatrix t) = 1 := by
    rw [← map_mul, Basis.toMatrix_mul_toMatrix_flip, map_one]
  refine ⟨f (t.toMatrix b) * diagonal (fun i => (p : ℚ_[p]) ^ (e i : ℤ)),
    diagonal (fun i => (p : ℚ_[p]) ^ (-(e i : ℤ))) * f (b.toMatrix t), ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _),
      columnDiagonalInverse (fun i => (e i : ℤ)), Matrix.one_mul, hu]
  rw [hs, Submodule.map_span, ← Set.range_comp, columnLattice]
  apply congrArg (Submodule.span ℤ_[p])
  apply congrArg Set.range
  funext j i
  rw [Matrix.mul_diagonal, zpow_natCast]
  change (((p : ℤ_[p]) ^ e j * b j i : ℤ_[p]) : ℚ_[p]) =
    ((t.toMatrix b i j : ℤ_[p]) : ℚ_[p]) * (p : ℚ_[p]) ^ e j
  rw [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, mul_comm]
  simp [t, Basis.toMatrix_apply]

theorem columnBasis_normalized (S : Submodule ℤ_[p] (Fin m → ℤ_[p]))
    (hr : finrank ℤ_[p] S = finrank ℤ_[p] (Fin m → ℤ_[p]))
    (A U : Matrix (Fin m) (Fin m) ℚ_[p]) (ua : U * A = 1) (e : Fin m → ℤ) :
    ∃ B V : Matrix (Fin m) (Fin m) ℚ_[p], B * V = 1 ∧
      (S.map integralInclusion).map
        ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ e j) * U)).restrictScalars
          ℤ_[p]) = columnLattice B := by
  obtain ⟨B,V,bv,h⟩ := columnBasis_integral S hr
  rw [h, mappedColumns]
  refine ⟨_, V * (A * diagonal (fun i => (p : ℚ_[p]) ^ (-e i))), ?_, rfl⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, bv, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc U, ua, Matrix.one_mul, columnDiagonalInverse]

end Q473Plus.Exact
