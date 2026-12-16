import Q484.Criterion.PairedChain
import Q484.Criterion.PairedTail

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Spectral Polynomial Real

variable {S A σ I L J : Type} [Fintype S] {B : S → Type} [∀ i, Fintype (B i)] [Fintype J]

set_option maxHeartbeats 1400000 in
theorem marked_post_select [Fintype L] [Nonempty L] [Nonempty A]
    (reindex : J ≃ (∀ i, B i))
    (t d r m : ℕ) (u v : σ → Fin (2*r+1) → ℤ) (hm : m ≤ r*d)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j))
    (hstar : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j)))
    (coord : (∀ i, B i) → Fin t → I)
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i)
      (Fin (n * u + 1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (main : ∀ b k, ∀ u : ℂ, u ≠ 0 →
      D * (log (φ b (fun j => ∏ i, (p k (coord j i)).eval u)) / log 2) ≤ base)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ Z, value Z = ⨆ b, D * (log (φ b (fun j => (Z (reindex.symm j) : ℂ))) / log 2))
    (Y : EuclideanSpace ℂ J) (ε M β : ℝ) (hM : 0 ≤ M)
    (hbudget : ε + Real.sqrt (Fintype.card J) * (2 * M / (2 : ℝ)^m) ≤ β)
    (happrox : ‖Y - traceVector (fun j =>
      let z := radixEval r (fun i => gaussianDigit r (u i) (v i)) 2 (networkPower t a T (coord (reindex j)))
      (z + star z).re)‖ ≤ ε)
    (hmass : ∀ j : J, let P := shiftedNetwork (networkPower t a T (coord (reindex j))) d r (fun i => gaussianDigit r (u i) (v i))
      (∑ i ∈ P.support, ‖P.coeff i‖) ≤ M) :
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ) (rounded : J → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖Y - traceVector rounded‖ ≤ β ∧ Nonempty (ModelData J rounded (value rounded) base overhead) := by
  let digit := fun i => gaussianDigit r (u i) (v i)
  let f := fun j => networkPower t a T (coord (reindex j))
  obtain ⟨n,hn⟩ := paired_dyadic d r m u v hm f
  let Z := fun j => dyadicTrunc {-(m : ℤ)} (fun _ => n j) m
  refine ⟨fun _ => {-(m : ℤ)}, fun j _ => n j, Z, rfl, ?_, ?_⟩
  · have eq : (fun j => (pairedTruncation d r m digit (f j)).re) = Z := by
      funext j
      rw [show pairedTruncation d r m digit (f j) = (Z j : ℂ) from (hn j).symm]
      rfl
    rw [← eq]
    exact (pairedTail d r m digit f (fun j => h _) Y ε M hM happrox hmass).trans hbudget
  · refine ⟨ModelData.relabel reindex Z ?_⟩
    refine pairedModel t d r m digit (fun i => gaussianDigit_natDegree_le r (u i) (v i))
      a T h p e hp hz hstar coord (Z ∘ reindex.symm) ?_ φ χ mult sumSites powSites
      D base overhead (value Z) hD hb ho main (hv Z)
    intro j
    simpa only [Function.comp_apply, f, Equiv.apply_symm_apply] using hn (reindex.symm j)

end Q484.HeightGrid

