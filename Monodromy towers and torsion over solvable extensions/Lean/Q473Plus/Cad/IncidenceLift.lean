import Q473Plus.Cad.ResidueBlock

open Set

namespace Q473Plus.Cad

variable {G Ω Y : Type*} [Group G] [Group Ω] [MulAction Ω Y]

theorem rational_lift_iff (σ : Ω →* G) (T : Subgroup G)
    (e : Y ≃ G ⧸ T) (he : ∀ ω y, e (ω • y) = σ ω • e y) :
    (∃ y : Y, ∀ ω : Ω, ω • y = y) ↔
      ∃ g : G, ∀ h ∈ σ.range, g⁻¹ * h * g ∈ T := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨g,hg⟩ := QuotientGroup.mk_surjective (e y)
    refine ⟨g, ?_⟩
    rintro _ ⟨ω,rfl⟩
    have h : (QuotientGroup.mk g : G ⧸ T) = QuotientGroup.mk (σ ω * g) := by
      change (QuotientGroup.mk g : G ⧸ T) = σ ω • QuotientGroup.mk g
      rw [hg, ← he, hy]
    simpa only [mul_assoc] using QuotientGroup.eq.mp h
  · rintro ⟨g,hg⟩
    refine ⟨e.symm (QuotientGroup.mk g), fun ω => e.injective ?_⟩
    rw [he, e.apply_symm_apply]
    symm
    change (QuotientGroup.mk g : G ⧸ T) = QuotientGroup.mk (σ ω * g)
    exact QuotientGroup.eq.mpr (by simpa only [mul_assoc] using hg _ ⟨ω,rfl⟩)

theorem rational_lift (σ : Ω →* G) (T : Subgroup G)
    (e : Y ≃ G ⧸ T) (he : ∀ ω y, e (ω • y) = σ ω • e y)
    (h : σ.range ≤ T) : ∃ y : Y, ∀ ω : Ω, ω • y = y := by
  apply (rational_lift_iff σ T e he).mpr
  exact ⟨1, fun x hx => by simpa using h hx⟩

end Q473Plus.Cad
