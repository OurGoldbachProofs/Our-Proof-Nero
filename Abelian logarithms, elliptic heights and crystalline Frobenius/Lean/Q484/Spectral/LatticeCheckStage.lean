import Q484.Spectral.LatticeCheckPorts
import Q484.Spectral.SweepLocalNorm

namespace Q484.Spectral
noncomputable section
open scoped Classical

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R} {g : Fin r → ℝ}
    (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (k : Fin (R^3)) (a : A) (y : ↥(reachedChecks R (P a).sites))
    (out : Equiv.Perm (ZMod (P a).m))
    (inp : ↥((P a).sites.erase (c.star a)) → Equiv.Perm (ZMod (P a).m))

abbrev checkRows := (e : nodeOutputs (latticeStart c seq) (seq.symm (sweepCheckNode k a y))) →
  ZMod (P e.val.1).m

abbrev checkCols := (e : nodeInputs (latticeStop c seq) (seq.symm (sweepCheckNode k a y))) →
  ZMod (P e.val.1).m

variable (sign : checkRows c seq k a y → checkCols c seq k a y → Bool)

def latticeCheckMatrix : Matrix (checkRows c seq k a y) (checkCols c seq k a y) ℂ :=
  Matrix.of fun x u =>
    if out (checkOutputWords c seq k a y x) +
        ∑ j, inp j (checkInputWords c seq k a y u j) = 0 then
      if sign x u then -1 else 1
    else 0

theorem latticeCheckMatrix_signed :
    signedSweepColumns (latticeCheckMatrix c seq k a y out inp sign) := by
  intro u
  let row := (checkOutputWords c seq k a y).trans out
  let target := -(∑ j, inp j (checkInputWords c seq k a y u j))
  refine ⟨row.symm target, ?_, ?_⟩
  · have h : out (checkOutputWords c seq k a y (row.symm target)) = target :=
      row.apply_symm_apply target
    simp only [latticeCheckMatrix, Matrix.of_apply, add_eq_zero_iff_eq_neg]
    split
    · split <;> simp
    · rename_i hn
      exact (hn h).elim
  · intro x hx
    have h : out (checkOutputWords c seq k a y x) ≠ target := by
      intro eq
      exact hx (row.injective (eq.trans (row.apply_symm_apply target).symm))
    simp only [latticeCheckMatrix, Matrix.of_apply, add_eq_zero_iff_eq_neg]
    split
    · rename_i he
      exact (h he).elim
    · rfl

end
end Q484.Spectral
