import Q484.Criterion.PrescribedDigits
import Q484.HeightGrid.PostSelect
import Q484.Criterion.NaturalNetwork

namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Spectral Polynomial Real

variable {S A σ I L J : Type} [Fintype S] {B : S → Type} [∀ i, Fintype (B i)] [Fintype J]

set_option maxHeartbeats 1400000 in
theorem marked_network_select [Fintype L] [Nonempty L] [Nonempty A]
    (reindex : J ≃ (∀ i, B i))
    (t d r m : ℕ) (z : σ → ℂ) (hm : m ≤ r*d)
    (mask : σ → Option Bool) (masked : ∀ i b, mask i = some b → z i = if b then 1 else 0)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (coord : (∀ i, B i) → Fin t → I)
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i)
      (Fin (n * u + 1)) (χ b n))
    (D base overhead : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (value : (J → ℝ) → ℝ)
    (hv : ∀ Z, value Z = ⨆ b, D * (log (φ b (fun j => (Z (reindex.symm j) : ℂ))) / log 2))
    (Y : EuclideanSpace ℂ J) (bound mass β : ℝ) (hM : 0 ≤ mass) (hb' : 1 ≤ bound)
    (hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ bound) (hr : ∀ i, ‖z i‖ ≤ 2^r)
    (hmass : ∀ x, let Q := networkPower t a T x
      (∑ i ∈ Q.support, ‖(Q.coeff i : ℂ)‖) ≤ mass)
    (hY : Y = traceVector (fun j =>
      let w := MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord (reindex j)))
      (w + star w).re))
    (hbudget : Real.sqrt (Fintype.card J) * (2 * (mass * ((d : ℝ) * (2 / (2 : ℝ)^r) * bound^d))) +
        Real.sqrt (Fintype.card J) * (2 * (mass * (2 * (2 * (r : ℝ) + 1))^d) / (2 : ℝ)^m) ≤ β)
    (degenerate : ∀ u v : σ → Fin (2*r+1) → ℤ,
      (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) →
      (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
        radixEval r (fun i => gaussianDigit r (u i) (v i)) y (MvPolynomial.X i) =
          if b then 1 else 0) →
      ∃ (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ),
        (∀ k i, (p k i).natDegree ≤ e k) ∧
        (∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
          radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j)) ∧
        (∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
          star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (T k.2 j))) ∧
        (∀ b k, ∀ w : ℂ, w ≠ 0 →
          D * (log (φ b (fun j => ∏ i, (p k (coord j i)).eval w)) / log 2) ≤ base)) :
    ∃ (support : J → Finset ℤ) (coeff : J → ℤ → ℤ) (rounded : J → ℝ),
      rounded = (fun i => dyadicTrunc (support i) (coeff i) m) ∧
      ‖Y - traceVector rounded‖ ≤ β ∧ Nonempty (ModelData J rounded (value rounded) base overhead) := by
  obtain ⟨u,v,hu,herr,hcoeff,fix⟩ := networkDigitsWithMask r z mask hr masked
  obtain ⟨p,e,hp,hzero,hstar,main⟩ := degenerate u v hu fix
  refine marked_post_select reindex t d r m u v hm a T h p e hp hzero hstar coord
    φ χ mult sumSites powSites D base overhead hD hb ho main value hv Y
    (Real.sqrt (Fintype.card J) * (2 * (mass * ((d : ℝ) * (2 / (2 : ℝ)^r) * bound^d))))
    (mass * (2 * (2 * (r : ℝ) + 1))^d) β (by positivity) hbudget ?_ ?_
  · rw [hY]
    refine pairedSampleError
      (fun j => MvPolynomial.eval₂ (Int.castRingHom ℂ) z (networkPower t a T (coord (reindex j))))
      (fun j => radixEval r (fun i => gaussianDigit r (u i) (v i)) 2
        (networkPower t a T (coord (reindex j)))) ?_
    intro j
    let x := coord (reindex j)
    refine (networkSensitivity t d r u v a T x z bound (2 / (2 : ℝ)^r) hb' (by positivity) hz ?_ (h x)).trans ?_
    · intro i
      simpa only [radixEval, MvPolynomial.eval₂Hom_X'] using herr i
    · exact mul_le_mul_of_nonneg_right (hmass x) (by have := zero_le_one.trans hb'; positivity)
  · intro j
    let x := coord (reindex j)
    have hm' : (∑ i ∈ (networkPower t a T x).support, |((networkPower t a T x).coeff i : ℝ)|) ≤ mass := by
      simpa only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs] using hmass x
    exact shiftedNetwork_mass _ d r (fun i => gaussianDigit r (u i) (v i)) (h x) hm'
      (fun i => gaussianDigit_natDegree_le r (u i) (v i)) hcoeff

end Q484.HeightGrid

