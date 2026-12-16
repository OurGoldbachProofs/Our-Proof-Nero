import Q473Plus.Effect.GenericThreshold
import Q473Plus.Effect.GenericSearch
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K R S Ω X : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    [Field S] [Algebra K S] [Field Ω] [Algebra K Ω] [TopologicalSpace X] [CompactSpace X] [PreirreducibleSpace X]
    {ι : Type} [Fintype ι] {l : ℕ} {m n r : ℕ → ℕ}

def genericBigThreshold [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (rational : X → Prop) (rat : {x // rational x} → R →ₐ[K] K)
    (L : ℤ × ℤ → Submodule K R)
    (unit : (1 : R) ∈ L (0,0)) (mul : ∀ d e, L d * L e ≤ L (d+e))
    (H : Fin l → R) (basis : L (1,0) = Submodule.span K (Set.range H))
    (ev : X → R →ₐ[K] Ω) (coordinates : ∀ x, ∃ i, ev x (H i) ≠ 0)
    (compat : ∀ x : {x // rational x}, ∀ u, ev x.val u = algebraMap K Ω (rat x u))
    (opens : ∀ b : ℕ, ∀ s ∈ L (b,-1), IsOpen {x | ev x s ≠ 0})
    (charts : ∀ x, ∃ f : R, ev x f ≠ 0 ∧
      1 ∈ Ideal.span (algebraMap R (Localization.Away f) '' (⋃ b : ℕ, (L (b,-1) : Set R))))
    (w : ∀ b, Fin (r b) → R) (span : ∀ b : ℕ, L (b,-1) = Submodule.span K (Set.range (w b)))
    (test : ℕ → Bool) (zeroTest : ∀ b, test b = true ↔ ¬ ∃ x, ∀ i, ev x (w b i) = 0)
    (g : R →ₐ[K] S) (V : Submodule K S) (bv : V = Submodule.span K (Set.range (g ∘ H)))
    (hn : ∀ j, g (H j) ≠ 0) (y : ι → S) (degree : ι → ℕ)
    (reg : ∀ i j, y i / g (H j)^(degree i) ∈ Algebra.adjoin K ((fun z => z / g (H j)) '' (V : Set S)))
    (gen : ∀ᶠ b : ℕ in atTop, (L (b,0)).map g.toLinearMap ≤ ⨆ i, Submodule.span K {y i} * V^(b-degree i))
    (P : ∀ b, Fin (n b) → R) (full : ∀ b : ℕ, L (b,0) = Submodule.span K (Set.range (P b)))
    (F : ∀ b, (Fin (m b) → K) →ₗ[K] R)
    (rangeF : ∀ b : ℕ, LinearMap.range (F b) = L (b,0))
    (inj : ∀ b, Function.Injective (g.toLinearMap.comp (F b)))
    {d e : ℕ} {J : Type} [Finite J] (z : Fin d → S) (hz : IsTranscendenceBasis K z)
    (u : S) (hu : u ≠ 0) (he : 0 < e) (j : Fin l)
    (A : J → Subalgebra K S) [∀ i, IsIntegrallyClosed (A i)] [∀ i, IsFractionRing (A i) S]
    (scale : J → S) (can : ∀ i, u * scale i ^ e ∈ A i)
    (forms : ∀ i t, u * z t * scale i ^ e ∈ A i)
    (extend : ∀ a : ℕ, ∀ s : S, (∀ i t, s * g (H t) * scale i ^ a ∈ A i) →
      ∃ v ∈ L (-1,a), g v = s)
    {rank : ℕ → ℕ} (D : ∀ a, Fin (rank a) → R)
    (complete : ∀ a : ℕ, L (-1,a) = Submodule.span K (Set.range (D a)))
    (closed : ∀ a : ℕ, ∀ s ∈ L (-1,a), IsClosed {x | ev x s = 0})
    (faithful : ∀ a : ℕ, ∀ s ∈ L (-1,a), (∀ x, ev x s = 0) → s = 0)
    : {out : ℕ × ℤ × R // ∀ E : Set X, IsClosed E → Eᶜ.Nonempty →
      (∀ x : {x // rational x}, x.val ∉ E →
        logHeight (rat x ∘ P out.1) - logHeight (rat x ∘ w out.1) ≤
        (logHeight (rat x ∘ P out.1) - logHeight (rat x ∘ w out.1))/2 +
        Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + out.2.1) →
      IsClosed ({x | ev x out.2.2 = 0} ∪ E) ∧ ({x | ev x out.2.2 = 0} ∪ E)ᶜ.Nonempty ∧
      {x | rational x} ⊆ {x | ev x out.2.2 = 0} ∪ E} := by
  let hit := genericSearch z hz u hu he (g ∘ H) j (hn j) A scale can forms L g extend D complete
  let a := hit.val.1
  let s := hit.val.2
  have hs : s ∈ L (-1,a) := hit.property.2.1
  have nz : ∃ x, ev x s ≠ 0 := by
    by_contra! bad
    exact hit.property.2.2 (faithful a s hs bad)
  have ranges (b : ℕ) : LinearMap.range (F (b*a)) = L ((b:ℤ)*a,0) := by
    rw [rangeF,Nat.cast_mul]
  let ans := genericThreshold b₀ M table rational rat L unit mul H basis ev coordinates compat
    opens charts w span test zeroTest hit.property.1 s hs (closed a s hs) nz g V bv hn y degree
    reg gen P full (m := fun b => m (b*a)) (fun b => F (b*a)) ranges (fun b => inj (b*a))
  exact ⟨(ans.val.1,ans.val.2,s),ans.property⟩
end Q473Plus.Effect
