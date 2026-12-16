import Q473Plus.Volume.Filtration
import Q473Plus.Volume.Rays

namespace Q473Plus.Volume

/-- A ray of the resolving fan. For an infinite ray the placeholder
order is unused in the correction term. -/
structure Ray where
  length : ℚ
  e : ℚ
  order : ℚ
  finiteRay : Prop
  length_nonneg : 0 ≤ length
  index_pos : 1 ≤ e
  order_pos : 0 < order

noncomputable def Ray.zeros (v : Ray) (ε : ℚ) : ℚ := by
  classical
  exact ε * v.e * v.length +
    (if ε * v.length < 1 ∧ v.finiteRay then v.e / v.order else 0) +
    (if ε * v.length < 1 ∧
        (if v.finiteRay then v.e < v.order else ε * v.e * v.length < 1)
      then v.e else 0)

theorem Ray.enough (v : Ray) (m : ℕ) {ε : ℚ} (hε : 0 ≤ ε) :
    (m : ℚ) ≤ m * v.zeros ε := by
  classical
  exact extension_vanishing m ε v.length v.e v.order v.finiteRay
    (by positivity) hε v.length_nonneg v.index_pos v.order_pos

variable {ι A ρ : Type} [AddCommGroup A] [Module ℂ A]
    (F : ι → ℕ → Submodule ℂ A) (regular : Submodule ℂ A)
    {ε : ℚ} (hε : 0 ≤ ε) (m : ℕ)
    (ray : ρ → Ray) (ord : A → ρ → ℚ)

/-- Both spaces live in the ambient space of rational pluriforms.
Only nonzero forms need an order function. -/
theorem surviving_sections_le
    (criterion : ∀ s : A, s ≠ 0 → (∀ i, (m : ℚ) ≤ ord s i) → s ∈ regular)
    (pullback : ∀ s : A, (∀ v, s ∈ F v m) → s ≠ 0 →
      ∀ i, (m : ℚ) * (ray i).zeros ε ≤ ord s i)
    (h : 0 ≤ ε) : (⨅ v, F v m) ≤ regular := by
  intro s hs
  by_cases hz : s = 0
  · rw [hz]
    exact regular.zero_mem
  apply criterion s hz
  intro i
  exact ((ray i).enough m h).trans (pullback s ((Submodule.mem_iInf _).mp hs) hz i)

variable [FiniteDimensional ℂ A]
    {W : ι → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    [∀ v, FiniteDimensional ℂ (W v)]

include hε in
noncomputable def restrictionsOfOrders
    (restriction : ∀ v j, F v j →ₗ[ℂ] W v)
    (exactness : ∀ v j (s : F v j), restriction v j s = 0 → s.val ∈ F v (j+1))
    (criterion : ∀ s : A, s ≠ 0 → (∀ i, (m : ℚ) ≤ ord s i) → s ∈ regular)
    (pullback : ∀ s : A, (∀ v, s ∈ F v m) → s ≠ 0 →
      ∀ i, (m : ℚ) * (ray i).zeros ε ≤ ord s i) : Restrictions ι m :=
  restrictionsOfFiltrations F restriction exactness m
    (Submodule.inclusion (surviving_sections_le F regular m ray ord criterion pullback hε))
    (Submodule.inclusion_injective _)

end Q473Plus.Volume
