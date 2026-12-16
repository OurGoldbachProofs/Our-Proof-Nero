import Q484.Criterion.PairedDyadic
import Q484.Criterion.PairedModel
import Q484.Criterion.ChainModel

namespace Q484.Criterion

open Q484.Readout Q484.Spectral Polynomial Real

variable {A σ I L : Type} [Fintype L] [Nonempty L] [Nonempty A]

/-- The same numerator determines the real tensor, the rounding in
the trace argument, and the tensor on the grouped spectral sites. -/
theorem pairedChainModel (s w t d r m : ℕ)
    (u v : σ → Fin (2*r+1) → ℤ) (hm : m ≤ r*d)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j))
    (hstar : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j)))
    (coord : ChainEntries s w t → Fin t → I)
    (φ : A → (((i : ChainSites s) → siteBasis s w t i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, (((i : ChainSites s) → Fin n → siteBasis s w t i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum (siteBasis s w t) (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n k : ℕ), SiteSum (fun i => Fin n → siteBasis s w t i)
      (Fin (n * k + 1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (main : ∀ b k, ∀ z : ℂ, z ≠ 0 →
      D * (log (φ b (fun j => ∏ i, (p k (coord ((groupLegs s w t).symm j) i)).eval z)) /
        log 2) ≤ base) :
    ∃ n : ChainEntries s w t → ℤ, ∃ Z : ChainEntries s w t → ℝ,
      Z = (fun j => dyadicTrunc {-(m : ℤ)} (fun _ => n j) m) ∧
      (∀ j, (Z j : ℂ) = pairedTruncation d r m (fun i => gaussianDigit r (u i) (v i))
        (networkPower t a T (coord j))) ∧
      Nonempty (ModelData (ChainEntries s w t) Z
        (⨆ b, D * (log (φ b (grouped s w t Z)) / log 2)) base overhead) := by
  obtain ⟨n, hn⟩ := paired_dyadic d r m u v hm (fun j => networkPower t a T (coord j))
  let Z := fun j => dyadicTrunc {-(m : ℤ)} (fun _ => n j) m
  refine ⟨n, Z, rfl, hn, ⟨chainModel Z ?_⟩⟩
  exact pairedModel t d r m (fun i => gaussianDigit r (u i) (v i))
    (fun i => gaussianDigit_natDegree_le r (u i) (v i)) a T h p e hp hz hstar
    (fun j => coord ((groupLegs s w t).symm j)) (Z ∘ (groupLegs s w t).symm)
    (fun j => hn ((groupLegs s w t).symm j))
    φ χ mult sumSites powSites D base overhead _ hD hb ho main rfl

end Q484.Criterion
