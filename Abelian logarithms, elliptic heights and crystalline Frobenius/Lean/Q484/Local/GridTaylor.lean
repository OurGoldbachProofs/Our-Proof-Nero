import Q484.Local.JetTailBridge
import Q484.Local.WaveShear
import Q484.Arch.GridEvaluation

namespace Q484.Local
open Q484.Arch MvPolynomial Filter
variable {F K I Y V : Type} [Field F] [NormedField K] [DecidableEq I] {d J : ℕ}

/-- Grid multiplication on jets over the receiving field. -/
noncomputable def localGridJet (S : Finset (Fin d → ℕ)) (a : I → (Fin d → ℕ) → K) :
    Matrix (I × ↥S) (I × ↥S) K :=
  Matrix.of fun y x => if y.1 = x.1 then
    (if x.2.val ≤ y.2.val then a x.1 (y.2.val - x.2.val) else 0) else 0

theorem gridTaylorBlocks (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : Y ≃ I × ↥S) (π : Equiv.Perm Y) (φ : F →+* K) (x : V → K)
    (a : I → (Fin d → ℕ) → K) (b : I → (Fin d → ℕ) → MvPolynomial V F)
    {P M : ℝ}
    (hb : ∀ i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      ‖a i k - eval x (MvPolynomial.map φ (b i k))‖ ≤ (2 : ℝ) ^ (-40 * P) ∧
      ‖a i k‖ ≤ (2 : ℝ) ^ M) :
    let original := waveShear π ((localGridJet S a).submatrix idx idx)
    let sample := (waveShear π ((polyGridJet S b).submatrix idx idx)).map (MvPolynomial.map φ)
    (∀ i j, ‖(original - sample.map (eval x)) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
    (∀ i j, ‖original i j‖ ≤ (2 : ℝ) ^ M) := by
  intro original sample
  have h (i j : Y) : ‖(original - sample.map (eval x)) i j‖ ≤ (2 : ℝ) ^ (-40 * P) ∧
      ‖original i j‖ ≤ (2 : ℝ) ^ M := by
    simp only [original, sample, Matrix.sub_apply, Matrix.map_apply, waveShear,
      Matrix.submatrix_apply, localGridJet, polyGridJet, Matrix.of_apply]
    split_ifs
    · exact hb _ _ ((Finset.sum_le_sum (fun l _ =>
        Nat.sub_le ((idx (π i)).2.val l) ((idx (π j)).2.val l))).trans
          (hj _ (idx (π i)).2.property))
    all_goals
      simp only [map_zero, sub_zero, norm_zero]
      constructor <;> positivity
  exact ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩

theorem gridTaylorEntry (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (z : V → K) (a : (V →₀ ℕ) → K) (value : K)
    {r δ M c P C : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : M ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (V →₀ ℕ))
    (trunc : ∀ u : V →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈C * P⌉₊ → u ∈ keep)
    (gauss : ∀ u, ‖a u‖ * δ ^ (∑ k ∈ u.support, u k) ≤ (2 : ℝ) ^ M)
    (series : HasSum (fun u => a u * ∏ k ∈ u.support, z k ^ u k) value) :
    ‖value - ∑ u ∈ keep, a u * ∏ k ∈ u.support, z k ^ u k‖ ≤ (2 : ℝ) ^ (-40 * P) ∧
    ‖value‖ ≤ (2 : ℝ) ^ M := by
  constructor
  · rw [norm_sub_rev]
    exact (taylorGaussTail ultra a (fun u => ∏ k ∈ u.support, z k ^ u k)
      (fun u => ∑ k ∈ u.support, u k) ⌈C * P⌉₊ keep trunc (M := (2 : ℝ) ^ M)
      (by positivity) hr margin
      gauss (taylorMonomialBound z hz) series).trans
        (taylorPrecision hr (hr.trans_lt margin) le_rfl ratio (taylorOrderBudget hp hc small scale))
  · classical
    have hlim : Tendsto (fun s : Finset (V →₀ ℕ) =>
        ∑ u ∈ s, a u * ∏ k ∈ u.support, z k ^ u k) atTop (nhds value) := series
    apply le_of_tendsto hlim.norm
    apply Eventually.of_forall
    intro s
    change ‖∑ u ∈ s, a u * ∏ k ∈ u.support, z k ^ u k‖ ≤ _
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, norm_zero]; positivity
    | @insert u s hu ih =>
      rw [Finset.sum_insert hu]
      apply (ultra _ _).trans
      refine max_le ?_ ih
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left ((taylorMonomialBound z hz u).trans
        (pow_le_pow_left₀ hr margin.le _)) (norm_nonneg _)).trans (gauss u)

/-- Both local Taylor hypotheses of markedWave for one place and one shift. -/
theorem gridTaylor (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (idx : Y ≃ I × ↥S) (π : Equiv.Perm Y) (φ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (z : V → K) (a : I → (Fin d → ℕ) → K)
    (b : I → (Fin d → ℕ) → (V →₀ ℕ) → MvPolynomial V F)
    {r δ M c P C : ℝ} (hr : 0 ≤ r) (hz : ∀ i, ‖z i‖ ≤ r) (margin : r < δ)
    (ratio : r / δ ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : M ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (V →₀ ℕ))
    (trunc : ∀ u : V →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈C * P⌉₊ → u ∈ keep)
    (gauss : ∀ i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ u,
      ‖eval z (MvPolynomial.map φ (b i k u))‖ * δ ^ (∑ l ∈ u.support, u l) ≤ (2 : ℝ) ^ M)
    (series : ∀ i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun u => eval z (MvPolynomial.map φ (b i k u)) *
        ∏ l ∈ u.support, z l ^ u l) (a i k)) :
    let raw := (polyGridJet S (fun i k => ∑ u ∈ keep,
      b i k u * monomial u (1 : F))).submatrix idx idx
    let original := waveShear π ((localGridJet S a).submatrix idx idx)
    let sample := (waveShear π raw).map (MvPolynomial.map φ)
    (∀ i j, ‖(original - sample.map (eval z)) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
    (∀ i j, ‖original i j‖ ≤ (2 : ℝ) ^ M) := by
  refine gridTaylorBlocks S hj idx π φ z a (fun i k =>
    ∑ u ∈ keep, b i k u * monomial u (1 : F)) ?_
  intro i k hk
  simp only [map_sum, map_mul, MvPolynomial.map_monomial, map_one, eval_monomial,
    one_mul, Finsupp.prod]
  exact gridTaylorEntry ultra z (fun u => eval z (MvPolynomial.map φ (b i k u)))
    (a i k) hr hz margin ratio hp hc small scale keep trunc (gauss i k hk) (series i k hk)

end Q484.Local

