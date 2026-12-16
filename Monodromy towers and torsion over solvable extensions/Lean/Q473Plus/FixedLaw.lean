import Q473Plus.TotalLog

namespace Q473Plus
open Filter Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

def LocalSpectrum (p : ℕ) : Prop :=
  ∃ (a : ℕ → Fin (2*A.dim) → ℕ) (r : Fin (2*A.dim) → ℚ)
    (b : Fin (2*A.dim) → ℕ → ℚ) (q : ℕ), 0 < q ∧
    (∀ j, Function.Periodic (b j) q) ∧
    (∀ h, Monotone (a h)) ∧ (∀ j, 0 ≤ r j) ∧
    ∀ᶠ h in atTop, Nonempty (PrimaryTower A p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
      ∀ j, (a h j : ℚ) = r j * 2^h + b j h

theorem fixed_law (S : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (support : ∀ p : ℕ, p.Prime → p ∉ S → ∀ x : SolTorsion A, p • x = 0 → x = 0)
    [∀ h, Finite (torsionOver A (solvableLayer K h))]
    (law : ∀ p ∈ S, LocalSpectrum A p) :
    LogLaw (fun h => Real.log (Nat.card (torsionOver A (solvableLayer K h)))) := by
  apply total_log_law A S hp support
  intro p h
  obtain ⟨a,r,b,q,hq,hb,_,_,hl⟩ := law p h
  exact primary_log_law (X := fun n => ↥(PrimaryTower A p n)) (hp p h) a r b hq hb hl

end Q473Plus
