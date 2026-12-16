import Q473Plus.Exact.UniformGeneration

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℤ_[p] V]

structure IntegralChart (p : ℕ) [Fact p.Prime] {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℤ_[p] V]
    (log : G → V) (U : Subgroup G) (M : Submodule ℤ_[p] V) where
  compact : CompactSpace U
  K : ℕ → Type
  [group : ∀ j, Group (K j)]
  [finite : ∀ j, Finite (K j)]
  π : ∀ j, U →* K j
  hp : ∀ j, IsPGroup p (K j)
  hs : ∀ j, Function.Surjective (π j)
  hm : Antitone fun j => (π j).ker
  hc : ∀ j, IsClosed ((π j).ker : Set U)
  hsep : ∀ x, (∀ j, π j x = 1) → x = 1
  e : U ≃ M
  eq : ∀ x, (e x).val = log x.val
  neg : ∀ x, e x⁻¹ = - e x
  pow : ∀ x, e (x^p) = (p : ℤ_[p]) • e x
  add : ∀ g h, ∃ z : M, (p : ℤ_[p]) • z = e (g*h) - (e g + e h)

theorem generatedChart (log : G → V) (U H : Subgroup G)
    (le : H ≤ U) (hc : IsClosed (H : Set G))
    (M : Submodule ℤ_[p] V) (span : Submodule.span ℤ_[p] (log '' (H : Set G)) = M)
    (c : IntegralChart p log U M) : H = U := by
  letI := c.compact
  letI := c.group
  letI := c.finite
  let J := H.comap U.subtype
  have closed : IsClosed (J : Set U) := hc.preimage continuous_subtype_val
  have image : M.subtype '' (c.e '' (J : Set U)) = log '' (H : Set G) := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,hx,(c.eq x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let t : U := ⟨x,le hx⟩
      exact ⟨c.e t,⟨t,hx,rfl⟩,c.eq t⟩
  have whole : Submodule.span ℤ_[p] (c.e '' (J : Set U)) = ⊤ := by
    rw [← image,← Submodule.map_span] at span
    apply top_unique
    intro x _
    have hx := x.property
    obtain ⟨y,hy,eq⟩ := (show x.val ∈
      (Submodule.span ℤ_[p] (c.e '' (J : Set U))).map M.subtype by rw [span]; exact hx)
    exact (show y = x from Subtype.ext eq) ▸ hy
  have h := uniformGeneration c.π c.hp c.hs c.hm c.hc c.hsep J closed c.e c.neg c.pow c.add whole
  apply le_antisymm le
  intro x hx
  change (⟨x,hx⟩ : U) ∈ J
  rw [h]
  exact Subgroup.mem_top _

end Q473Plus.Exact
