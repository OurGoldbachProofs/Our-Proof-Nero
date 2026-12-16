import Q484.Spectral.SampleGaussian

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev EndIndex (s d : ℕ) := (Fin s → Fin 2) × Fin d

noncomputable def weightedChain (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (y : ChainEntries s d t) : GaussianInt[X] :=
  q * ∏ k, (L * polynomialChain (M ((y k).1 0)) s * R)
    ((y k).1 2, (y k).2 1) ((y k).1 1, (y k).2 0)

/-- A common shift can be used for different sample chains.
All excess powers of the interpolation node enter the scalar. -/
theorem weightedChain_eval (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (N l m r : ℕ) (z : ℂ) (hz : z ≠ 0) (b : Bool) :
    let f := if b then gaussianPlus else gaussianMinus
    signedEvaluation (t := t) (weightedChain q M L R) N z b =
      (gaussianEval f N z q * z ^ (t*(l+s*m+r))) •
        (fun y => ∏ k : Fin t,
          (L.map (gaussianEval f l z) *
            gaugeProduct (fun i => (M (fun j => y (.inr j) k) i).map (gaussianEval f m z)) s *
            R.map (gaussianEval f r z)) (y (.inl 1) k) (y (.inl 0) k) : SiteTensor s d t) := by
  intro f
  funext y
  change gaussianEval f N z (q * ∏ k : Fin t, (L * polynomialChain
    (M (fun j => y (.inr j) k)) s * R) (y (.inl 1) k) (y (.inl 0) k)) =
    (gaussianEval f N z q * z ^ (t*(l+s*m+r))) *
      ∏ k : Fin t, (L.map (gaussianEval f l z) *
        gaugeProduct (fun i => (M (fun j => y (.inr j) k) i).map (gaussianEval f m z)) s *
        R.map (gaussianEval f r z)) (y (.inl 1) k) (y (.inl 0) k)
  simp_rw [← gaussianMatrix_chain f m z hz, ← gaussianMatrix_mul f l _ z hz,
    ← gaussianMatrix_mul f _ r z hz]
  simp only [Matrix.map_apply, gaussianEval, map_mul, map_prod, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow,
    ← pow_mul]
  rw [Nat.mul_comm t]
  field_simp

theorem weightedChain_degree (q : GaussianInt[X])
    (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (l m r : ℕ) (hM : ∀ w i, i < s → entryDegreeLE (M w i) m)
    (hL : entryDegreeLE L l) (hR : entryDegreeLE R r) (y : ChainEntries s d t) :
    (weightedChain q M L R y).natDegree ≤ q.natDegree + t * (l+s*m+r) := by
  unfold weightedChain
  refine natDegree_mul_le.trans (Nat.add_le_add le_rfl ?_)
  let P := fun k => (L * polynomialChain (M ((y k).1 0)) s * R)
    ((y k).1 2, (y k).2 1) ((y k).1 1, (y k).2 0)
  have hP (k : Fin t) : (P k).natDegree ≤ l+s*m+r := by
    have h := entryDegree_mul (entryDegree_mul hL
      (polynomialChain_degree (M ((y k).1 0)) (fun _ => m) s (hM _))) hR
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    exact h _ _
  suffices ∀ S : Finset (Fin t), (∏ k ∈ S, P k).natDegree ≤ S.card * (l+s*m+r) by
    simpa only [Finset.card_univ, Fintype.card_fin] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.succ_mul, Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (hP k) ih)

end Q484.Spectral
