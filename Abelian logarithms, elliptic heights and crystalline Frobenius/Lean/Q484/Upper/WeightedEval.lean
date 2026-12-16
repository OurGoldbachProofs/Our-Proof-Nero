import Q484.Upper.PowerApprox
import Q484.Spectral.WeightedChain
import Q484.Spectral.SampleProjection

namespace Q484.Upper
open Q484.Spectral Polynomial
open scoped Classical

noncomputable def evaluatedEntry {ι : Type} [Fintype ι] [DecidableEq ι] {s d : ℕ}
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X])
    (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (l m r : ℕ) (x : Entry s d) : ℂ :=
  (L.map (gaussianEval gaussianPlus l 2) *
    gaugeProduct (fun i => (M (x.1 0) i).map (gaussianEval gaussianPlus m 2)) s *
    R.map (gaussianEval gaussianPlus r 2)) (x.1 2, x.2 1) (x.1 1, x.2 0)

private theorem weightedAtTwo {ι : Type} [Fintype ι] [DecidableEq ι] {s d : ℕ}
    (t N : ℕ) (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X])
    (R : Matrix ι (EndIndex s d) GaussianInt[X]) (l m r : ℕ) :
    (gaussianEval gaussianPlus N 2 q * (2 : ℂ) ^ (t*(l+s*m+r))) •
      powerVector (evaluatedEntry M L R l m r) t =
    gaussianSampleArray N (weightedChain (t := t) q M L R) := by
  ext y : 1
  change (gaussianEval gaussianPlus N 2 q * (2 : ℂ) ^ (t*(l+s*m+r))) *
    (∏ k, evaluatedEntry M L R l m r (y k)) =
      gaussianEval gaussianPlus N 2 (weightedChain q M L R y)
  unfold weightedChain evaluatedEntry
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  simp_rw [← gaussianMatrix_chain gaussianPlus m 2 h2,
    ← gaussianMatrix_mul gaussianPlus l _ 2 h2, ← gaussianMatrix_mul gaussianPlus _ r 2 h2]
  simp only [Matrix.map_apply, gaussianEval, map_mul, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow,
    ← pow_mul]
  rw [Nat.mul_comm t]
  field_simp

/-- The common shift N is used once, on the weight. All internal matrix
shifts are compensated before taking the real part of the finite sum. -/
theorem weightedEval {K J : Type} [Fintype J] {s d : ℕ} (t N : ℕ)
    {C H : J → Type} [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (q : K → J → GaussianInt[X])
    (M : K → ∀ v, (Fin s → Fin 2) → ℕ →
      Matrix (C v × H v) (C v × H v) GaussianInt[X])
    (L : K → ∀ v, Matrix (EndIndex s d) (C v × H v) GaussianInt[X])
    (R : K → ∀ v, Matrix (C v × H v) (EndIndex s d) GaussianInt[X])
    (l m r : J → ℕ) (c' : K → J → ℂ) (Z : K → J → Entry s d → ℂ)
    (hc : ∀ ξ v, c' ξ v = gaussianEval gaussianPlus N 2 (q ξ v) *
      (2 : ℂ) ^ (t*(l v+s*m v+r v)))
    (hZ : ∀ ξ v, Z ξ v = evaluatedEntry (M ξ v) (L ξ v) (R ξ v) (l v) (m v) (r v))
    (ξ : K) (j : ChainEntries s d t) :
    let p := ∑ v, weightedChain (q ξ v) (M ξ v) (L ξ v) (R ξ v) j
    ((∑ v, c' ξ v • powerVector (Z ξ v) t) j).re =
      ∑ k ∈ gaussianSupport N p, (gaussianRealCoeff N p k : ℝ) * (2 : ℝ) ^ k := by
  intro p
  let P := fun v => weightedChain (t := t) (q ξ v) (M ξ v) (L ξ v) (R ξ v)
  have hs : (∑ v, c' ξ v • powerVector (Z ξ v) t) =
      gaussianSampleArray N (fun y => ∑ v, P v y) := by
    calc
      _ = ∑ v, gaussianSampleArray N (P v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hc ξ v, hZ ξ v]
        exact weightedAtTwo t N (q ξ v) (M ξ v) (L ξ v) (R ξ v) (l v) (m v) (r v)
      _ = _ := by
        ext y
        simp [gaussianSampleArray, gaussianEval, map_sum, Finset.mul_sum]
  rw [hs]
  exact gaussian_projection_two N p

end Q484.Upper
