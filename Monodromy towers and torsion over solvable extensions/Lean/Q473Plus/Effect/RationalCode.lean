import Q473Plus.Effect.QuotientGraph

namespace Q473Plus.Effect.Atlas

/-- An invariant presentation class has a rational quotient code even
when the chosen embedding of the presentation is not rational. -/
theorem rational_code {F E P ι : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    (act : (E ≃ₐ[F] E) → P → P) {equiv : P → P → Prop}
    {codes : P → (ι → E) → Prop}
    (hc : Separates equiv codes)
    (stable : ∀ σ p x, codes p x → codes (act σ p) (σ ∘ x))
    (p : P) (fixed : ∀ σ, equiv (act σ p) p)
    (x : ι → E) (hx : codes p x) :
    ∃ y : ι → F, algebraMap F E ∘ y = x := by
  have h (i : ι) : x i ∈ Set.range (algebraMap F E) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (x i)).mpr
    intro σ
    exact congrFun ((hc _ _ _ _ (stable σ p x hx) hx).mpr (fixed σ)) i
  choose y hy using h
  exact ⟨y, funext hy⟩

theorem rational_separation {F E P ι Y : Type*} [Field F] [Field E] [Algebra F E]
    {equiv : P → P → Prop} {codes : P → (ι → E) → Prop} (hc : Separates equiv codes)
    (p : Y → P) (distinct : ∀ a b, equiv (p a) (p b) → a = b)
    (x : Y → ι → F) (hx : ∀ a, codes (p a) (algebraMap F E ∘ x a)) :
    Function.Injective x := by
  intro a b he
  exact distinct a b ((hc _ _ _ _ (hx a) (hx b)).mp (congrArg (fun z => algebraMap F E ∘ z) he))

end Q473Plus.Effect.Atlas
