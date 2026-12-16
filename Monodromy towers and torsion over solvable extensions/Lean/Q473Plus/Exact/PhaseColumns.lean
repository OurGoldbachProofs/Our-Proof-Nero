import Mathlib

namespace Q473Plus.Exact
open Matrix Filter

variable {p : ℕ} [Fact p.Prime] {ι S : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def columnLattice (A : Matrix ι ι ℚ_[p]) : Submodule ℤ_[p] (ι → ℚ_[p]) :=
  Submodule.span ℤ_[p] (Set.range fun j => fun i => A i j)

theorem mappedColumns (A B : Matrix ι ι ℚ_[p]) :
    (columnLattice B).map ((Matrix.toLin' A).restrictScalars ℤ_[p]) =
      columnLattice (A * B) := by
  rw [columnLattice,Submodule.map_span,columnLattice]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem phaseColumnForm (phase : ℕ → S) (A U : Matrix ι ι ℚ_[p])
    (inv : A * U = 1) (e : ℕ → ι → ℤ)
    (N : ℕ → Submodule ℤ_[p] (ι → ℚ_[p]))
    (B : S → Matrix ι ι ℚ_[p])
    (norm : ∀ᶠ n in atTop,
      (N n).map ((Matrix.toLin'
        (diagonal (fun i => (p : ℚ_[p]) ^ (-e n i)) * U)).restrictScalars ℤ_[p]) =
          columnLattice (B (phase n))) :
    ∀ᶠ n in atTop, N n = columnLattice
      (A * diagonal (fun i => (p : ℚ_[p]) ^ e n i) * B (phase n)) := by
  filter_upwards [norm] with n hn
  rw [← mappedColumns,← hn]
  let X := A * diagonal (fun i => (p : ℚ_[p]) ^ e n i)
  let Y := diagonal (fun i => (p : ℚ_[p]) ^ (-e n i)) * U
  have prod : X * Y = 1 := by
    unfold X Y
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (diagonal _),diagonal_mul_diagonal]
    have one : (fun i => (p : ℚ_[p]) ^ e n i * (p : ℚ_[p]) ^ (-e n i)) =
        (fun _ : ι => (1 : ℚ_[p])) := by
      funext i
      rw [← zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by
        exact_mod_cast (Fact.out : Nat.Prime p).ne_zero),add_neg_cancel,zpow_zero]
    rw [one,diagonal_one,Matrix.one_mul,inv]
  have left (v : ι → ℚ_[p]) :
      (Matrix.toLin' X).restrictScalars ℤ_[p]
        ((Matrix.toLin' Y).restrictScalars ℤ_[p] v) = v := by
    change X *ᵥ (Y *ᵥ v) = v
    rw [Matrix.mulVec_mulVec,prod,Matrix.one_mulVec]
  ext v
  constructor
  · intro hv
    exact ⟨_,⟨v,hv,rfl⟩,left v⟩
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
    exact (left w).symm ▸ hw

end Q473Plus.Exact
