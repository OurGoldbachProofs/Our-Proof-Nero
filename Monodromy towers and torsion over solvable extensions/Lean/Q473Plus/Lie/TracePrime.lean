import Q473Plus.Lie.TraceRank
import Q473Plus.Effect.Swap

namespace Q473Plus.Lie.Primes
open Q473.Rank Q473.PrimeBridge Q473Plus.Effect.Swap

/-- Trace data on the coefficient field of a stabilised line.
Only containment in the geometric algebra is required of the rational
endomorphisms over the auxiliary field. -/
def TraceModel {N σ : Type} [Fintype N] [DecidableEq N] [Fintype σ]
    (A : σ → Matrix N N ℤ) (g : ℕ) (K : Type) [Field K] : Prop :=
  ∃ (E : Subalgebra K (Matrix N N K)) (r : ℕ) (e dual : Fin r → Matrix N N K)
    (S : Matrix (N × N) (N × N) K),
    TraceBases E e dual ∧
    (∀ i j a b, S (i,j) (a,b) = ∑ t, e t i a * dual t j b) ∧
    swapPoly S (2*g) = 0 ∧ (∀ y : σ → K, linComb A y ∈ E)

theorem prime_bound_of_trace_model
    {g p C D : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]
    {T : Type} {σ : T → Type} [∀ t, Fintype (σ t)]
    (A : ∀ t, σ t → Matrix (Fin (2*g)) (Fin (2*g)) ℤ)
    (ρ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)) (hq : StableQuotients A C ρ)
    (x : Fin (2*g) → ZMod p) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ u ∈ Subgroup.derivedSeries G h, (ρ u).mulVec x = x)
    (hmodels : D < p → ∀ (t : T) (L : IntermediateField (ZMod p) (AlgebraicClosure (ZMod p))),
      TraceModel (A t) g L) :
    p ≤ max C (max D (2 * g + 1)) := by
  by_contra! hlarge
  obtain ⟨hC, hD⟩ := max_lt_iff.mp hlarge
  obtain ⟨hD, hg⟩ := max_lt_iff.mp hD
  obtain ⟨t, L, y, hy⟩ := rankOne_of_large_prime A hC ρ hq x hx h hfix
  obtain ⟨E, r, e, dual, S, hb, hs, hpoly, hmem⟩ := hmodels hD t L
  have hgood : ∀ m : ℕ, 2 ≤ m → m ≤ 2*g → (m : L)^2 ≠ 1 := by
    intro m hm hm'
    exact sub_ne_zero.mp (trace_factor_ne_zero (p := p) L hm (by omega))
  exact no_rankOne_of_trace_tensor hb S hs (fixed_zero S g hpoly hgood) _ (hmem y) hy

end Q473Plus.Lie.Primes
