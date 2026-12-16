import Q484.Curve.Integration

namespace Q484.Curve

variable {G H K V W : Type*} [AddCommGroup G] [AddCommGroup H] [Field K]
    [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

theorem scheme_division_iff (e : G ≃+ H) (Γ : AddSubgroup G) (Δ : AddSubgroup H)
    (he : Γ.map e.toAddMonoidHom = Δ) (x : G) :
    x ∈ divisionSet Γ ↔ e x ∈ divisionSet Δ := by
  subst Δ
  constructor
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, n • x, hx, map_nsmul e n x⟩
  · rintro ⟨n, hn, y, hy, h⟩
    have hxy : y = n • x := e.injective (h.trans (map_nsmul e n x).symm)
    exact ⟨n, hn, hxy ▸ hy⟩

theorem scheme_log_iff (e : G ≃+ H) (Γ : AddSubgroup G) (Δ : AddSubgroup H)
    (he : Γ.map e.toAddMonoidHom = Δ) (L : G →+ V) (M : H →+ W)
    (A : V ≃ₗ[K] W) (ha : ∀ x, A (L x) = M (e x)) (x : G) :
    x ∈ logPreimage Γ L K ↔ e x ∈ logPreimage Δ M K := by
  subst Δ
  let S := Submodule.span K (L '' (Γ : Set G))
  let T := Submodule.span K (M '' (Γ.map e.toAddMonoidHom : Set H))
  change L x ∈ S ↔ M (e x) ∈ T
  rw [← ha]
  constructor
  · have h : S ≤ T.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      change A (L y) ∈ T
      rw [ha]
      exact Submodule.subset_span ⟨e y, ⟨y, hy, rfl⟩, rfl⟩
    exact fun hx => h hx
  · have h : T ≤ S.comap A.symm.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      change A.symm (M (e y)) ∈ S
      rw [← ha, A.symm_apply_apply]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    intro hx
    have hh : A.symm (A (L x)) ∈ S := h hx
    rwa [A.symm_apply_apply] at hh

theorem scheme_strict (e : G ≃+ H) (Γ : AddSubgroup G) (Δ : AddSubgroup H)
    (he : Γ.map e.toAddMonoidHom = Δ) (L : G →+ V) (M : H →+ W)
    (A : V ≃ₗ[K] W) (ha : ∀ x, A (L x) = M (e x))
    (hs : divisionSet Δ ⊂ logPreimage Δ M K) :
    divisionSet Γ ⊂ logPreimage Γ L K := by
  refine ⟨fun x hx => (scheme_log_iff e Γ Δ he L M A ha x).mpr
    (hs.1 ((scheme_division_iff e Γ Δ he x).mp hx)), ?_⟩
  intro h
  apply hs.2
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  exact (scheme_division_iff e Γ Δ he x).mp (h ((scheme_log_iff e Γ Δ he L M A ha x).mpr hy))

end Q484.Curve
