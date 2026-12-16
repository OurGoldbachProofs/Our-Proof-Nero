import Q473Plus.Effect.TwistGeneration
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [Fintype ι] {l a : ℕ} {m n : ℕ → ℕ}

def twistSearch [DecidableEq K] [Encodable K]
    {Ω X κ : Type} [Field Ω] [Algebra K Ω] [Fintype κ] (ha : 0 < a)
    (x : Fin l → S) (V : Submodule K S) (basis : V = Submodule.span K (Set.range x))
    (Y : ι → Submodule K S) (degree clear : ι → ℕ)
    (charts : ∀ i j, ∀ y ∈ Y i, y*x j^(clear i) ∈ V^(degree i+clear i))
    (M : ℕ → Submodule K S)
    (gen : ∀ᶠ b in atTop, M b ≤ ⨆ i, Y i * V^(b-degree i))
    (A : ∀ b, Matrix (Fin (m b)) (Fin a → Fin (n b)) K)
    (z : ∀ b, Fin (n b) → S) (E : ∀ b, (Fin (m b) → K) →ₗ[K] S)
    (inj : ∀ b, Function.Injective (E b))
    (col : ∀ b w, E b ((A b).col w) = ∏ i, z b (w i))
    (base : ∀ b, V^b ≤ Submodule.span K (Set.range (z b)))
    (target : ∀ b, LinearMap.range (E b) ≤ M (b*a))
    (T : ℕ → Submodule K S)
    (ev : X → S →ₐ[K] Ω) (coordinates : ∀ x, ∃ s ∈ V, ev x s ≠ 0)
    (step : ∀ b, T b * V ≤ T (b+1)) (d : κ → ℕ)
    (cover : ∀ x, ∃ i, ∃ s ∈ T (d i), ev x s ≠ 0)
    (test : ℕ → Bool) (exactTest : ∀ b, test b = true ↔ ∀ x, ∃ s ∈ T b, ev x s ≠ 0) :
    Σ b : ℕ, {B : Matrix (Fin a → Fin (n b)) (Fin (m b)) K //
      (∀ x, ∃ s ∈ T b, ev x s ≠ 0) ∧ A b * B = 1} :=
  let hit := findProductStage A test (twist_test V T ev coordinates step d cover test exactTest)
    (chart_product_surjective ha x V basis Y degree clear charts M gen A z E inj col base target)
  ⟨hit.1,hit.2.val,(exactTest _).mp hit.2.property.1,hit.2.property.2⟩
end Q473Plus.Effect
