import Q484.Smooth.FullColumn
import Q484.Compression.DistinguishedLift

namespace Q484.Smooth
open Q484.Compression

variable {Λ R I : Type*} [Fintype Λ] [DecidableEq Λ] [DecidableEq I]
    {H : ℕ}

noncomputable def fullPhase (J : ℕ) (z : Λ → ℂ × ℂ) :=
  Matrix.blockDiagonal (fun l => characterAction J (z l))

theorem fullPhase_zero (J : ℕ) : fullPhase J (0 : Λ → ℂ × ℂ) = 1 := by
  simp only [fullPhase, Pi.zero_apply, characterAction_zero]
  exact Matrix.blockDiagonal_one

theorem fullPhase_add (J : ℕ) (z w : Λ → ℂ × ℂ) :
    fullPhase J (z+w) = fullPhase J z * fullPhase J w := by
  simp only [fullPhase, Pi.add_apply, characterAction_add]
  exact Matrix.blockDiagonal_mul _ _

noncomputable def phaseDirection (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (p : R → ℤ) (l : Λ) : ℂ × ℂ := (a l (-p), b (-p))

theorem fullPhase_direction (J : ℕ) (a : Λ → (R → ℤ) →+ ℂ) (b : (R → ℤ) →+ ℂ)
    (p : R → ℤ) (u : ℤ) :
    fullPhase J ((u : ℂ) • phaseDirection a b p) = fullAction J a b (u • p) := by
  unfold fullPhase fullAction
  apply congrArg Matrix.blockDiagonal
  funext l
  rw [← smul_neg, map_zsmul, map_zsmul]
  simp only [Pi.smul_apply, phaseDirection, Prod.smul_mk, zsmul_eq_mul, smul_eq_mul]

theorem phaseBlock_lift (Y : Type*) (e : I ≃ Fin H) (A : Matrix Y Y ℂ) :
    Matrix.blockDiagonal (fun _ : I => A) =
      distinguishedLift ((Equiv.prodComm Y I).trans (Equiv.prodCongr e (Equiv.refl Y))) A := by
  ext ⟨y,i⟩ ⟨z,j⟩ : 1
  change (if i = j then A y z else 0) =
    (1 : Matrix (Fin H) (Fin H) ℂ) (e i) (e j) * A y z
  simp [Matrix.one_apply,e.injective.eq_iff,ite_mul]

end Q484.Smooth
