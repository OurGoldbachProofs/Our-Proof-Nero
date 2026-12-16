import Q473Plus.Effect.TwistChart
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [Field S] [Algebra K S]
    {ι : Type} [Fintype ι] {l a : ℕ} {m n : ℕ → ℕ}

def chartSearch [DecidableEq K] [Encodable K]
    {R Ω X : Type} [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
    [TopologicalSpace X] [CompactSpace X]
    (W : Submodule K R) (T : ℕ → Submodule K R)
    (ev : X → R →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ W, ev x s ≠ 0)
    (step : ∀ b, T b * W ≤ T (b+1))
    (opens : ∀ b, ∀ s ∈ T b, IsOpen {x | ev x s ≠ 0})
    (localData : ∀ x, ∃ f s t : R, ev x f ≠ 0 ∧
      (∃ u : ℕ, f^u * (s*t-1) = 0) ∧ ∃ b k : ℕ, f^k * s ∈ T b)
    {r : ℕ → ℕ} (w : ∀ b, Fin (r b) → R)
    (span : ∀ b, T b = Submodule.span K (Set.range (w b)))
    (test : ℕ → Bool) (zeroTest : ∀ b, test b = true ↔ ¬ ∃ x, ∀ i, ev x (w b i) = 0)
    (ha : 0 < a)
    (x : Fin l → S) (V : Submodule K S) (basis : V = Submodule.span K (Set.range x))
    (hn : ∀ j, x j ≠ 0) (y : ι → S) (degree : ι → ℕ)
    (reg : ∀ i j, y i / x j^(degree i) ∈ Algebra.adjoin K ((fun z => z / x j) '' (V : Set S)))
    (M : ℕ → Submodule K S)
    (gen : ∀ᶠ b in atTop, M b ≤ ⨆ i, Submodule.span K {y i} * V^(b-degree i))
    (A : ∀ b, Matrix (Fin (m b)) (Fin a → Fin (n b)) K)
    (z : ∀ b, Fin (n b) → S) (E : ∀ b, (Fin (m b) → K) →ₗ[K] S)
    (inj : ∀ b, Function.Injective (E b))
    (col : ∀ b w, E b ((A b).col w) = ∏ i, z b (w i))
    (base : ∀ b, V^b ≤ Submodule.span K (Set.range (z b)))
    (target : ∀ b, LinearMap.range (E b) ≤ M (b*a)) :
    Σ b : ℕ, {B : Matrix (Fin a → Fin (n b)) (Fin (m b)) K //
      (∀ x, ∃ s ∈ T b, ev x s ≠ 0) ∧ A b * B = 1} := by
  have ht : ∀ b, test b = true ↔ ∀ x, ∃ s ∈ T b, ev x s ≠ 0 := by
    intro b
    rw [zeroTest,span]
    simp only [not_exists,not_forall,test_sections,ne_eq]
  exact regularSearch W T ev coordinates step opens (chart_sections T ev localData)
    test ht ha x V basis hn y degree reg M gen A z E inj col base target
end Q473Plus.Effect
