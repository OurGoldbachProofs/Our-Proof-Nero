import SymSieveCollisionDef
namespace SymPrime.Sieve
noncomputable def boxWeight {r : ℕ} (C : ℝ) (h : Fin r → ℕ) : ℝ :=
  ∏ i : Fin (r+1), ∏ j ∈ Finset.Ioi i,
    collision C ((Fin.cons 0 h : Fin (r+1) → ℕ) j - (Fin.cons 0 h : Fin (r+1) → ℕ) i)
end SymPrime.Sieve
