import Q473Plus.CompactSpectrum
import Q473Plus.Exact.ProsolvableSpace
import Q473Plus.Exact.CharacterClosure
namespace Q473Plus
open Exact Matrix Filter Module
variable {m p : ℕ} [Fact p.Prime] (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℤ_[p]))
    [CompactSpace H]

theorem compact_theorem [∀ h, Finite (characterFixed H h)]
    (semi : CompletelyReducible (rationalAction H)) (ref : FreeLieReferences p) :
    ∃ W : Submodule ℚ_[p] (Fin m → ℚ_[p]),
      IsGreatest {V | stableUnder (rationalAction H) ⊤ V ∧ prosolvableOn H V} W ∧
      (∀ V, ∀ h : stableUnder (rationalAction H) ⊤ V,
        V ≤ W ↔ Group.IsSolvable (residualImage H V h)) ∧
      ∃ (a : ℕ → Fin m → ℕ) (r : Fin m → ℚ) (b : Fin m → ℕ → ℚ) (q : ℕ),
        0 < q ∧ (∀ j, Function.Periodic (b j) q) ∧ (∀ n, Monotone (a n)) ∧
        (∀ j, 0 ≤ r j) ∧ Fintype.card {j // 0 < r j} = finrank ℚ_[p] W ∧
        ∀ᶠ n in atTop, Nonempty (characterFixed H n ≃+ (∀ j, ZMod (p ^ a n j))) ∧
          ∀ j, (a n j : ℚ) = r j * 2^n + b j n := by
  refine ⟨coreSpace H,largest_prosolvable H,?_,compact_spectrum H semi ref⟩
  intro V h
  exact Iff.trans ⟨fun sub g hg x hx => sub hx g hg,fun kill x hx g hg => kill g hg x hx⟩
    (constituent_solvable H V h)
end Q473Plus
