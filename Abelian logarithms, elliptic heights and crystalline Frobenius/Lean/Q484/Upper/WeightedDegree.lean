import Q484.Spectral.WeightedChain

namespace Q484.Upper
open Q484.Spectral Polynomial
open scoped Classical

private theorem degreeAlongChain {s d t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : GaussianInt[X]) (M : (Fin s → Fin 2) → ℕ → Matrix ι ι GaussianInt[X])
    (L : Matrix (EndIndex s d) ι GaussianInt[X]) (R : Matrix ι (EndIndex s d) GaussianInt[X])
    (l r : ℕ) (m : ℕ → ℕ)
    (hM : ∀ w i, i < s → entryDegreeLE (M w i) (m i))
    (hL : entryDegreeLE L l) (hR : entryDegreeLE R r) (y : ChainEntries s d t) :
    (weightedChain q M L R y).natDegree ≤
      q.natDegree + t * (l + (∑ i ∈ Finset.range s, m i) + r) := by
  unfold weightedChain
  refine natDegree_mul_le.trans (Nat.add_le_add le_rfl ?_)
  let P := fun k => (L * polynomialChain (M ((y k).1 0)) s * R)
    ((y k).1 2, (y k).2 1) ((y k).1 1, (y k).2 0)
  have hP (k : Fin t) : (P k).natDegree ≤ l + (∑ i ∈ Finset.range s, m i) + r :=
    entryDegree_mul (entryDegree_mul hL
      (polynomialChain_degree (M ((y k).1 0)) m s (hM _))) hR _ _
  suffices ∀ S : Finset (Fin t), (∏ k ∈ S, P k).natDegree ≤
      S.card * (l + (∑ i ∈ Finset.range s, m i) + r) by
    simpa only [Finset.card_univ, Fintype.card_fin] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk, Nat.succ_mul, Nat.add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (hP k) ih)

variable {K J : Type} [Fintype J] {s d : ℕ} (t N : ℕ)
    {C H : J → Type} [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (q : K → J → GaussianInt[X])
    (M : K → ∀ v, (Fin s → Fin 2) → ℕ →
      Matrix (C v × H v) (C v × H v) GaussianInt[X])
    (L : K → ∀ v, Matrix (EndIndex s d) (C v × H v) GaussianInt[X])
    (R : K → ∀ v, Matrix (C v × H v) (EndIndex s d) GaussianInt[X])

/-- The degree bound is independent of the number of summands. Each
summand can have a different internal dimension and station profile. -/
theorem weightedDegreeProfile (n l : J → ℕ) (m : J → ℕ → ℕ) (r : J → ℕ)
    (hq : ∀ ξ v, (q ξ v).natDegree ≤ n v)
    (hM : ∀ ξ v w i, i < s → entryDegreeLE (M ξ v w i) (m v i))
    (hL : ∀ ξ v, entryDegreeLE (L ξ v) (l v))
    (hR : ∀ ξ v, entryDegreeLE (R ξ v) (r v))
    (budget : ∀ v, n v + t * (l v + (∑ i ∈ Finset.range s, m v i) + r v) ≤ 2*N) :
    ∀ ξ (j : ChainEntries s d t),
      (∑ v, weightedChain (q ξ v) (M ξ v) (L ξ v) (R ξ v) j).natDegree ≤ 2*N := by
  intro ξ j
  suffices ∀ S : Finset J,
      (∑ v ∈ S, weightedChain (q ξ v) (M ξ v) (L ξ v) (R ξ v) j).natDegree ≤ 2*N
    from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.sum_insert hv]
    refine (natDegree_add_le _ _).trans (max_le ?_ ih)
    exact (degreeAlongChain _ _ _ _ _ _ _ (hM ξ v) (hL ξ v) (hR ξ v) j).trans
      ((Nat.add_le_add_right (hq ξ v) _).trans (budget v))

theorem weightedDegree (n l m r : J → ℕ)
    (hq : ∀ ξ v, (q ξ v).natDegree ≤ n v)
    (hM : ∀ ξ v w i, i < s → entryDegreeLE (M ξ v w i) (m v))
    (hL : ∀ ξ v, entryDegreeLE (L ξ v) (l v))
    (hR : ∀ ξ v, entryDegreeLE (R ξ v) (r v))
    (budget : ∀ v, n v + t * (l v + s*m v + r v) ≤ 2*N) :
    ∀ ξ (j : ChainEntries s d t),
      (∑ v, weightedChain (q ξ v) (M ξ v) (L ξ v) (R ξ v) j).natDegree ≤ 2*N := by
  refine weightedDegreeProfile t N q M L R n l (fun v _ => m v) r hq hM hL hR ?_
  intro v
  simpa only [Finset.sum_const, Finset.card_range, smul_eq_mul] using budget v

end Q484.Upper
