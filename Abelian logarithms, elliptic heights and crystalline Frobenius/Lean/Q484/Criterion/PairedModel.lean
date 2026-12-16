import Q484.Criterion.RadixModel
import Q484.Readout.PairedNetwork

namespace Q484.Criterion
open Q484.Readout Q484.Spectral Polynomial Real

variable {S A σ I L : Type} [Fintype S] {B : S → Type} [∀ i, Fintype (B i)]

abbrev PairedIndex (r d : ℕ) (L : Type) :=
  (Fin (2*r*d+1) × L) ⊕ (Fin (2*r*d+1) × L)

/-- Use a separate degeneration for the conjugate contribution at every node. -/
noncomputable def pairedModel [Fintype L] [Nonempty L] [Nonempty A]
    (t d r m : ℕ) (digit : σ → ℂ[X]) (hdigit : ∀ i, (digit i).natDegree ≤ 2*r)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (p : PairedIndex r d L → I → ℂ[X]) (e : PairedIndex r d L → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inl k) j).eval 0 =
      radixEval r digit (radixNode k.1) (T k.2 j))
    (hstar : ∀ k : Fin (2*r*d+1) × L, ∀ j, (p (.inr k) j).eval 0 =
      star (radixEval r digit (radixNode k.1) (T k.2 j)))
    (coord : (∀ i, B i) → Fin t → I) (Z : (∀ i, B i) → ℝ)
    (hZ : ∀ j, (Z j : ℂ) = pairedTruncation d r m digit (networkPower t a T (coord j)))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (PairedIndex r d L) (φ b))
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i)
      (Fin (n * u + 1)) (χ b n))
    (D base overhead z : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (PairedIndex r d L)) / log 2) ≤ overhead)
    (main : ∀ b k, ∀ u : ℂ, u ≠ 0 →
      D * (log (φ b (fun j => ∏ i, (p k (coord j i)).eval u)) / log 2) ≤ base)
    (value : z = ⨆ b, D * (log (φ b (fun j => (Z j : ℂ))) / log 2)) :
    ModelData (∀ i, B i) Z z base overhead := by
  let q := fun k (j : ∀ i, B i) => ∏ i, p k (coord j i)
  let c := fun k : Fin (2*r*d+1) × L =>
    truncateAt (r*d) m (Lagrange.basis Finset.univ radixNode k.1) *
      radixNode k.1 ^ (r*d) * radixEval r digit (radixNode k.1) (a k.2)
  refine {
    L := PairedIndex r d L
    A := A
    p := q
    e := fun k => t * e k
    hp := ?_
    P := fun b U => D * (log (φ b U) / log 2)
    D := D / log 2
    hD := div_nonneg hD.le (Real.log_nonneg (by norm_num))
    main := ?_
    power := ?_
    c := Sum.elim c (fun k => star (c k))
    decomp := ?_
    sumBound := ?_
    value := value }
  · intro k j
    unfold q
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hp k (coord j i))).trans
      (by simp)
  · intro b k u hu
    simpa only [q, eval_prod] using main b k u hu
  · intro b k n hn' w c hw he
    let H := powSites b n (t * e k)
    exact modelPower n (t * e k) hn' (φ b) (χ b n) H.ψ (mult b n)
      H.mono H.add H.nonneg H.scalar D base hD hb (fun j => q k j) w c hw he
  · funext j
    rw [hZ, pairedTruncation_sum t d r m digit hdigit a T h, Fintype.sum_sum_type]
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Sum.elim_inl, Sum.elim_inr, q, eval_prod, hz, hstar, Finset.sum_add_distrib, c]
  · intro b U hU
    let H := sumSites b
    have hcard : 1 ≤ (Fintype.card (PairedIndex r d L) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (PairedIndex r d L) from Fintype.card_pos)
    have hh := (mul_nonneg hD.le (div_nonneg (Real.log_nonneg hcard)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).trans ho
    exact modelSumBound (φ b) H.ψ H.mono H.add H.nonneg H.scalar D base overhead hD
      (add_nonneg hb hh) ho _ U hU

end Q484.Criterion

