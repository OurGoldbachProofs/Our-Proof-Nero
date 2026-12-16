import Q473Plus.Effect.SectionDenominators
namespace Q473Plus.Effect
open Matrix Filter
open scoped Pointwise
variable {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {ι : Type} [Fintype ι] {l a : ℕ} {m n : ℕ → ℕ}

theorem chart_product_surjective (ha : 0 < a)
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
    (target : ∀ b, LinearMap.range (E b) ≤ M (b*a)) :
    ∀ᶠ b in atTop, Function.Surjective (A b).mulVec := by
  have high := finite_section_clearing V Y degree (fun i => l*clear i+1)
    (fun i => clear_on_charts x V (Y i) basis (charts i)) M gen
  exact eventual_product_surjective ha V M high A z E inj col base target
end Q473Plus.Effect
