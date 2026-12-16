import Q473Plus.Effect.LocalStageSearch
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K R S Ω X : Type} [Field K] [NumberField K] [CommRing R] [Algebra K R]
    [Field S] [Algebra K S] [Field Ω] [Algebra K Ω] [TopologicalSpace X] [CompactSpace X] [PreirreducibleSpace X]
    {ι : Type} [Fintype ι] {a l : ℕ} {m n r : ℕ → ℕ}

def localThreshold [DecidableEq K] [DecidableEq R] [Encodable K]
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
    (ha : 0 < a) (s : R) (hs : s ∈ L (-1,a))
    (closed : IsClosed {x | ev x s = 0}) (nz : ∃ x, ev x s ≠ 0)
    (g : R →ₐ[K] S) (V : Submodule K S) (bv : V = Submodule.span K (Set.range (g ∘ H)))
    (hn : ∀ j, g (H j) ≠ 0) (y : ι → S) (degree : ι → ℕ)
    (reg : ∀ i j, y i / g (H j)^(degree i) ∈ Algebra.adjoin K ((fun z => z / g (H j)) '' (V : Set S)))
    (gen : ∀ᶠ b : ℕ in atTop, (L (b,0)).map g.toLinearMap ≤ ⨆ i, Submodule.span K {y i} * V^(b-degree i))
    (P : ∀ b, Fin (n b) → R) (full : ∀ b : ℕ, L (b,0) = Submodule.span K (Set.range (P b)))
    (F : ∀ b, (Fin (m b) → K) →ₗ[K] R)
    (rangeF : ∀ b : ℕ, LinearMap.range (F b) = L ((b:ℤ)*a,0))
    (inj : ∀ b, Function.Injective (g.toLinearMap.comp (F b)))
    : {out : ℕ × ℤ // ∀ E : Set X, IsClosed E → Eᶜ.Nonempty →
      (∀ x : {x // rational x}, x.val ∉ E →
        logHeight (rat x ∘ P out.1) - logHeight (rat x ∘ w out.1) ≤
        (logHeight (rat x ∘ P out.1) - logHeight (rat x ∘ w out.1))/2 +
        Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + out.2) →
      IsClosed ({x | ev x s = 0} ∪ E) ∧ ({x | ev x s = 0} ∪ E)ᶜ.Nonempty ∧
      {x | rational x} ⊆ {x | ev x s = 0} ∪ E} := by
  have p (b : ℕ) (i) : P b i ∈ L (b,0) := by rw [full]; exact Submodule.subset_span ⟨i,rfl⟩
  have h (i) : H i ∈ L (1,0) := by rw [basis]; exact Submodule.subset_span ⟨i,rfl⟩
  have base (b) : V^b ≤ Submodule.span K (Set.range (g ∘ P b)) := by
    rw [bv]
    exact section_base L unit mul H h _ (full b) g
  let hit := localStageSearch L unit mul H basis ev coordinates opens charts w span
    test zeroTest ha s hs g V bv hn y degree reg gen P p F rangeF inj base
  let b := hit.1
  let u := hit.2.val
  have hw : ∀ x, ∃ i, ev x (w b i) ≠ 0 := hit.2.property.1
  refine ⟨(b,fieldThreshold u.2.1 u.2.2 M),?_⟩
  intro E ce ne vojta
  obtain ⟨x,hx⟩ := nz
  have : Nonempty (Fin l) := (coordinates x).nonempty
  have : Nonempty (Fin (r b)) := (hw x).nonempty
  exact geometric_exceptional b₀ M table rational rat ev compat s closed ⟨x,hx⟩ H (w b) (P b)
    (rational_nonzero rational rat ev compat H coordinates)
    (rational_nonzero rational rat ev compat (w b) hw) ha u.1 u.2.1 hit.2.property.2.1
    u.2.2 (F b) hit.2.property.2.2.1 hit.2.property.2.2.2 E ce ne vojta
end Q473Plus.Effect
