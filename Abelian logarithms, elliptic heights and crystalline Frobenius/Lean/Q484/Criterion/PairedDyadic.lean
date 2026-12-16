import Q484.Readout.PairedNetwork
import Q484.Spectral.Dyadic

namespace Q484.Criterion

open Q484.Readout Q484.Spectral

theorem single_dyadic {m : ℕ} {z : ℂ} {n : ℤ} (h : (2 : ℂ) ^ m * z = n) :
    (dyadicTrunc {-(m : ℤ)} (fun _ => n) m : ℂ) = z := by
  simp only [dyadicTrunc, Finset.filter_singleton, le_refl, if_true, Finset.sum_singleton,
    zpow_neg, zpow_natCast, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [← h]
  field_simp

/-- Use the same integer numerator for the paired interpolation and
the entry tested by the two-error obstruction. -/
theorem paired_dyadic {σ J : Type} (d r m : ℕ)
    (u v : σ → Fin (2*r+1) → ℤ) (hm : m ≤ r*d) (p : J → MvPolynomial σ ℤ) :
    ∃ n : J → ℤ, ∀ j, (dyadicTrunc {-(m : ℤ)} (fun _ => n j) m : ℂ) =
      pairedTruncation d r m (fun i => gaussianDigit r (u i) (v i)) (p j) := by
  choose n hn using fun j => pairedTruncation_integral d r m u v hm (p j)
  exact ⟨n, fun j => single_dyadic (hn j)⟩

end Q484.Criterion
