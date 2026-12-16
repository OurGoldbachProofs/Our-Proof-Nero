import Q473Plus.Exact.CompactLogGeneration

namespace Q473Plus.Exact
variable {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℤ_[p] V]

theorem compactChart (log : G → V) (U H : Subgroup G)
    [CompactSpace U] [ZeroDimensionalSpace U]
    (limit : ∀ x : U, Filter.Tendsto (fun n : ℕ => x^(p^n)) Filter.atTop (nhds 1))
    (le : H ≤ U) (hc : IsClosed (H : Set G))
    (M : Submodule ℤ_[p] V) (span : Submodule.span ℤ_[p] (log '' (H : Set G)) = M)
    (e : U ≃ M) (eq : ∀ x, (e x).val = log x.val)
    (neg : ∀ x, e x⁻¹ = - e x)
    (pow : ∀ x, e (x^p) = (p : ℤ_[p]) • e x)
    (add : ∀ g h, ∃ z : M, (p : ℤ_[p]) • z = e (g*h) - (e g + e h)) : H = U := by
  let J := H.comap U.subtype
  have closed : IsClosed (J : Set U) := hc.preimage continuous_subtype_val
  have image : M.subtype '' (e '' (J : Set U)) = log '' (H : Set G) := by
    ext v
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x.val,hx,(eq x).symm⟩
    · rintro ⟨x,hx,rfl⟩
      let t : U := ⟨x,le hx⟩
      exact ⟨e t,⟨t,hx,rfl⟩,eq t⟩
  have whole : Submodule.span ℤ_[p] (e '' (J : Set U)) = ⊤ := by
    rw [← image,← Submodule.map_span] at span
    apply top_unique
    intro x _
    have hx := x.property
    obtain ⟨y,hy,eq⟩ := (show x.val ∈
      (Submodule.span ℤ_[p] (e '' (J : Set U))).map M.subtype by rw [span]; exact hx)
    exact (show y = x from Subtype.ext eq) ▸ hy
  have h := compactLogGeneration limit J closed e neg pow add whole
  apply le_antisymm le
  intro x hx
  change (⟨x,hx⟩ : U) ∈ J
  rw [h]
  exact Subgroup.mem_top _

end Q473Plus.Exact

