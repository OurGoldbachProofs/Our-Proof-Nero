import Q484.Signed.CMMarkMixed
import Q484.Signed.CMMarkHExpActual

namespace Q484.Signed
open Q484.HeightGrid PowerSeries

variable {F : Type} [NormedField F] [NumberField F]

theorem cmMarkMixed_zero_eq_hExp (x b : ℕ → F) (db : ∀ i, b (i+1) = x i) (n : ℕ) :
    cmMarkMixed b 0 n = cmMarkHExp x (b 0) n := by
  have rate (i : ℕ) : cmMarkHRate x (b 0) i = -b i := by
    cases i with
    | zero => rfl
    | succ i => rw [cmMarkHRate, db]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [cmMarkMixed_succ, cmMarkHExp_succ]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp [rate, ih (n-i) (by omega), mul_assoc]

theorem cmMarkMixed_zero_coeff (x b : ℕ → F) (db : ∀ i, b (i+1) = x i) (n : ℕ) :
    cmMarkMixed b 0 n =
      (n.factorial : F) * coeff n (hExpSeries (hJetKernel x (b 0))) :=
  (cmMarkMixed_zero_eq_hExp x b db n).trans (cmMarkHExp_coeff x (b 0) n)

end Q484.Signed
