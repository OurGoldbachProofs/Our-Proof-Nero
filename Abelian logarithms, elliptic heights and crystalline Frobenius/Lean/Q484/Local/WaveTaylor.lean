import Q484.Local.GridTaylor

namespace Q484.Local
open Q484.Arch Q484.Tensor MvPolynomial

set_option maxHeartbeats 1500000 in
/-- One algebraic raw matrix for all places. The coefficient series need agree
with the algebraic model only on the finite retained support. -/
theorem waveTaylor {F I V W : Type} [Field F] [DecidableEq I]
    {m₀ s₀ d J : ℕ} (y : ℝ)
    (S : Finset (Fin d → ℕ)) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (K : W → Type) [∀ v, NormedField (K v)] [∀ v, Algebra F (K v)]
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (π : W → Equiv.Perm (I × ↥S)) (x : ∀ v, V → K v)
    (a : ∀ v, waveDomain m₀ s₀ y → I → (Fin d → ℕ) → K v)
    (b : (Fin (m₀*s₀) × Bool) → ℤ → I → (Fin d → ℕ) → (V →₀ ℕ) → MvPolynomial V F)
    (coeffs : ∀ v, waveDomain m₀ s₀ y → I → (Fin d → ℕ) → (V →₀ ℕ) → K v)
    {r δ : W → ℝ} {M c P C : ℝ} (hr : ∀ v, 0 ≤ r v)
    (hz : ∀ v i, ‖x v i‖ ≤ r v) (margin : ∀ v, r v < δ v)
    (ratio : ∀ v, r v / δ v ≤ (2 : ℝ) ^ (-c)) (hp : 0 ≤ P) (hc : 0 < c)
    (small : M ≤ P) (scale : 41 ≤ c * C)
    (keep : Finset (V →₀ ℕ))
    (trunc : ∀ u : V →₀ ℕ, (∑ k ∈ u.support, u k) ≤ ⌈C * P⌉₊ → u ∈ keep)
    (model : ∀ v (u : waveDomain m₀ s₀ y) i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      ∀ l ∈ keep, eval (x v) (MvPolynomial.map (algebraMap F (K v))
        (b u.1.1 u.1.2 i k l)) = coeffs v u i k l)
    (gauss : ∀ v u i (k : Fin d → ℕ), (∑ j, k j) ≤ J → ∀ l,
      ‖coeffs v u i k l‖ * δ v ^ (∑ j ∈ l.support, l j) ≤ (2 : ℝ) ^ M)
    (series : ∀ v u i (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      HasSum (fun l => coeffs v u i k l * ∏ j ∈ l.support, x v j ^ l j) (a v u i k)) :
    let raw := fun t z => polyGridJet S (fun i k => ∑ l ∈ keep,
      b t z i k l * monomial l (1 : F))
    let original := fun v u => waveShear (π v) (localGridJet S (a v u))
    let sample := fun v (u : waveDomain m₀ s₀ y) =>
      (waveShear (π v) (raw u.1.1 u.1.2)).map (MvPolynomial.map (algebraMap F (K v)))
    (∀ v (u : waveDomain m₀ s₀ y) i j,
      ‖(original v u - (sample v u).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
    (∀ v (u : waveDomain m₀ s₀ y) i j, ‖original v u i j‖ ≤ (2 : ℝ) ^ M) := by
  intro raw original sample
  have h (v : W) (u : waveDomain m₀ s₀ y) :
      (∀ i j, ‖(original v u - (sample v u).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
      (∀ i j, ‖original v u i j‖ ≤ (2 : ℝ) ^ M) := by
    refine gridTaylorBlocks S hj (Equiv.refl (I × ↥S)) (π v) (algebraMap F (K v))
      (x v) (a v u) (fun i k => ∑ l ∈ keep, b u.1.1 u.1.2 i k l * monomial l (1 : F)) ?_
    intro i k hk
    have ht := gridTaylorEntry (ultra v) (x v) (coeffs v u i k) (a v u i k)
      (hr v) (hz v) (margin v) (ratio v) hp hc small scale keep trunc
      (gauss v u i k hk) (series v u i k hk)
    refine ⟨?_, ht.2⟩
    simp only [map_sum, map_mul, MvPolynomial.map_monomial, map_one,
      eval_monomial, one_mul, Finsupp.prod]
    have he : (∑ l ∈ keep, eval (x v) (MvPolynomial.map (algebraMap F (K v))
        (b u.1.1 u.1.2 i k l)) * ∏ j ∈ l.support, x v j ^ l j) =
        ∑ l ∈ keep, coeffs v u i k l * ∏ j ∈ l.support, x v j ^ l j := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [model v u i k hk l hl]
    rw [he]
    exact ht.1
  exact ⟨fun v u => (h v u).1, fun v u => (h v u).2⟩

end Q484.Local
