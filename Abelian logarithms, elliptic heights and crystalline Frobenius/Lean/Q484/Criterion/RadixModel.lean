import Q484.Readout.RadixAssembly
import Q484.Criterion.ModelAssembly
import Q484.Criterion.SpectralPower

namespace Q484.Criterion
open Q484.Readout Q484.Spectral Polynomial Real

variable {S A σ I L : Type} [Fintype S] {B : S → Type} [∀ i, Fintype (B i)]

/-- Direct sum and local monotonicity for one choice of the summand index. -/
structure SiteSum (B : S → Type) [∀ i, Fintype (B i)] (N : Type) [Fintype N]
    (φ : ((∀ i, B i) → ℂ) → ℝ) where
  ψ : ((∀ i, N × B i) → ℂ) → ℝ
  mono : ∀ (M : ∀ i, Matrix (B i) (N × B i) ℂ) V, φ (contractSites M V) ≤ ψ V
  add : ∀ U, ψ (blockTensor U) = ∑ j, φ (U j)
  nonneg : ∀ x, 0 ≤ φ x
  scalar : ∀ (c : ℂ) x, φ (c • x) ≤ φ x

/-- Combine radix interpolation with the polynomial degeneration of each
single chain. Degrees, specialization, both spectral sums and the cost
at zero are derived on the same sites. -/
noncomputable def radixModel [Fintype L] [Nonempty L] [Nonempty A]
    (t d r m : ℕ) (digit : σ → ℂ[X]) (hdigit : ∀ i, (digit i).natDegree ≤ 2*r)
    (a : L → MvPolynomial σ ℤ) (T : L → I → MvPolynomial σ ℤ)
    (h : ∀ x, (networkPower t a T x).totalDegree ≤ d)
    (v : Fin (2*r*d+1) → ℂ) (hv : Function.Injective v) (hn : ∀ i, v i ≠ 0)
    (p : Fin (2*r*d+1) × L → I → ℂ[X]) (e : Fin (2*r*d+1) × L → ℕ)
    (hp : ∀ k i, (p k i).natDegree ≤ e k)
    (hz : ∀ i l j, (p (i,l) j).eval 0 = radixEval r digit (v i) (T l j))
    (coord : (∀ i, B i) → Fin t → I) (Z : (∀ i, B i) → ℝ)
    (hZ : ∀ j, (Z j : ℂ) = truncateAt (r*d) m
      (shiftedNetwork (networkPower t a T (coord j)) d r digit))
    (φ : A → ((∀ i, B i) → ℂ) → ℝ)
    (χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ)
    (mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n)
    (sumSites : ∀ b, SiteSum B (Fin (2*r*d+1) × L) (φ b))
    (powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i)
      (Fin (n * u + 1)) (χ b n))
    (D base overhead z : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (ho : D * (log (Fintype.card (Fin (2*r*d+1) × L)) / log 2) ≤ overhead)
    (main : ∀ b k, ∀ u : ℂ, u ≠ 0 →
      D * (log (φ b (fun j => ∏ i, (p k (coord j i)).eval u)) / log 2) ≤ base)
    (value : z = ⨆ b, D * (log (φ b (fun j => (Z j : ℂ))) / log 2)) :
    ModelData (∀ i, B i) Z z base overhead := by
  let q := fun k (x : Fin t → I) => ∏ j, p k (x j)
  refine modelAssembly v hv hn (truncateAt (r*d) m) (r*d) t
    (fun x => shiftedNetwork (networkPower t a T x) d r digit)
    (fun x => shiftedNetwork_degree _ d r digit (h x) hdigit)
    (fun w l => radixEval r digit w (a l)) (fun w l j => radixEval r digit w (T l j))
    q (shiftedNetwork_power t d r digit a T h) ?_ coord Z hZ (fun k => t * e k)
    ?_ (fun b U => D * (log (φ b U) / log 2)) z base overhead (D / log 2)
    (div_nonneg hD.le (Real.log_nonneg (by norm_num))) ?_ ?_ ?_ value
  · intro i l x
    simp only [q, eval_prod, hz]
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
      H.mono H.add H.nonneg H.scalar D base hD hb (fun j => q k (coord j)) w c hw he
  · intro b U hU
    let H := sumSites b
    have hcard : 1 ≤ (Fintype.card (Fin (2*r*d+1) × L) : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card (Fin (2*r*d+1) × L) from Fintype.card_pos)
    have hh := (mul_nonneg hD.le (div_nonneg (Real.log_nonneg hcard)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)))).trans ho
    exact modelSumBound (φ b) H.ψ H.mono H.add H.nonneg H.scalar D base overhead hD
      (add_nonneg hb hh) ho _ U hU

end Q484.Criterion
