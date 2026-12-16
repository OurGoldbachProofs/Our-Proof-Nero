import Q473Plus.Effect.ChartRatios
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [Field S] [Algebra K S]
    {ι : Type} [Fintype ι] {l a : ℕ} {m n : ℕ → ℕ}

theorem regular_surjective (ha : 0 < a)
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
    ∀ᶠ b in atTop, Function.Surjective (A b).mulVec := by
  have hx : ∀ j, x j ∈ V := fun j => by
    rw [basis]
    exact Submodule.subset_span ⟨j,rfl⟩
  choose k hk using fun i => common_clear V x hx hn (y i) (degree i) (reg i)
  exact chart_product_surjective ha x V basis (fun i => Submodule.span K {y i})
    degree k hk M gen A z E inj col base target

def regularSearch [DecidableEq K] [Encodable K]
    {R Ω X : Type} [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
    [TopologicalSpace X] [CompactSpace X]
    (W : Submodule K R) (T : ℕ → Submodule K R)
    (ev : X → R →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ W, ev x s ≠ 0)
    (step : ∀ b, T b * W ≤ T (b+1))
    (opens : ∀ b, ∀ s ∈ T b, IsOpen {x | ev x s ≠ 0})
    (sections : ∀ x, ∃ b, ∃ s ∈ T b, ev x s ≠ 0)
    (test : ℕ → Bool) (exactTest : ∀ b, test b = true ↔ ∀ x, ∃ s ∈ T b, ev x s ≠ 0)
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
      (∀ x, ∃ s ∈ T b, ev x s ≠ 0) ∧ A b * B = 1} :=
  let hit := findProductStage A test
    ((twist_compact W T ev coordinates step opens sections).mono fun b hb => (exactTest b).mpr hb)
    (regular_surjective ha x V basis hn y degree reg M gen A z E inj col base target)
  ⟨hit.1,hit.2.val,(exactTest _).mp hit.2.property.1,hit.2.property.2⟩
end Q473Plus.Effect
