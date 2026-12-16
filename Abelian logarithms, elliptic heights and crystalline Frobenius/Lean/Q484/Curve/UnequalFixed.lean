import Q484.Curve.ProjectionDescent
import Q484.Rank.GeometricStable

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
local notation "Ω" => AlgebraicClosure ℚ

theorem fixed_geometric_unit (A : AbelianVariety ℚ)
    {B D : Type*} [Ring B] [Algebra ℚ B] [DivisionRing D] [Algebra ℚ D]
    (G : Subgroup (B ≃ₐ[ℚ] B)) (ground : D →ₐ[ℚ] B)
    (inc : ↥(geometricEndomorphisms A Ω) →+ B)
    (inj : Function.Injective inc)
    (clear : ∀ z : B, ∃ n : ℕ, 0 < n ∧ ∃ s, inc s = n • z)
    (base : ∀ s : endRing A Ω, ∃ d : D,
      inc ⟨s.val,rational_is_geometric A Ω s⟩ = ground d)
    (action : ∀ σ : Ω ≃ₐ[ℚ] Ω, ∃ τ : G, ∀ s : ↥(geometricEndomorphisms A Ω),
      inc ⟨conjugateAdd σ s.val,geometric_end_stable A Ω σ s.val s.property⟩ = τ.val (inc s))
    (z : B) (fix : ∀ τ : G, τ.val z = z) (hne : z ≠ 0) : IsUnit z := by
  have := over_smooth A.variety A.variety
  have := baseOver_reduced A Ω
  have := reduced_smooth_scheme (A.variety ⊗ A.variety).hom
  obtain ⟨n,hn,s,hs⟩ := clear z
  have he (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) : s.val (σ • x) = σ • s.val x := by
    obtain ⟨τ,hτ⟩ := action σ
    have h := hτ s
    rw [hs,map_nsmul,fix,← hs] at h
    have hh : conjugateAdd σ s.val = s.val := congrArg Subtype.val (inj h)
    have hx := DFunLike.congr_fun hh (σ • x)
    change σ • s.val (σ⁻¹ • σ • x) = s.val (σ • x) at hx
    rw [inv_smul_smul] at hx
    exact hx.symm
  have hd := geometric_end_descent A Ω (doubleBase_reduced A Ω) _ s.property he
  obtain ⟨d,hd'⟩ := base ⟨s.val,hd⟩
  have hz : ground ((n : ℚ)⁻¹ • d) = z := by
    change inc s = ground d at hd'
    rw [map_smul,← hd',hs,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hnd : (n : ℚ)⁻¹ • d ≠ 0 := by
    intro h
    rw [h,map_zero] at hz
    exact hne hz.symm
  rw [← hz]
  exact (isUnit_iff_ne_zero.mpr hnd).map ground

end Q484.Curve
