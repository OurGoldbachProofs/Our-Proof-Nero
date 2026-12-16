import Q473Plus.Lie.ApproxTree
namespace Q473Plus.Lie.Greenberg.ApproxTree
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem integral_tree {σ D : Type} [Finite σ] [DecidableEq (MvPolynomial σ ℤ)]
    (test : Finset (MvPolynomial σ ℤ) → MvPolynomial σ ℤ → D → Bool)
    (f : MvPolynomial σ ℤ)
    (base : Finset (MvPolynomial σ ℤ)) (gen : ∀ F : Finset (MvPolynomial σ ℤ), base ⊆ F →
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).IsPrime →
      algebraMap _ (MvPolynomial σ ℚ) f ∉
        rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F →
      ∃ q d, algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) q ∉
        rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F ∧ test F q d = true)
    : ∃ u, check test f base u = true := by
  refine exists_tree test f ((Submonoid.pos ℤ).map (C (σ := σ))) ?_ base gen
  rintro _ ⟨a,ha,rfl⟩
  change 0 < a at ha
  refine ⟨a.toNat,by omega,?_⟩
  rw [← map_natCast (C (σ := σ) : ℤ →+* MvPolynomial σ ℤ),Int.toNat_of_nonneg ha.le]

end Q473Plus.Lie.Greenberg.ApproxTree

