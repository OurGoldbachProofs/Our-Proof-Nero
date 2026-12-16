import Q473Plus.Cad.IncidenceLift
import Mathlib.FieldTheory.Galois.Infinite

namespace Q473Plus.Cad

variable {K L B G : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  [CommRing B] [Algebra K B] [Group G]

theorem descend_fiber (y : B →ₐ[K] L)
    (fixed : ∀ ω : L ≃ₐ[K] L, ∀ b, ω (y b) = y b) :
    ∃ z : B →ₐ[K] K, ∀ b, algebraMap K L (z b) = y b := by
  have lift : ∀ b, ∃ a : K, algebraMap K L a = y b := fun b =>
    IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed (y b)).mpr
      fun ω => fixed ω b)
  choose z hz using lift
  have inj := (algebraMap K L).injective
  exact ⟨{
    toFun := z
    map_one' := inj (by simp only [hz, map_one])
    map_zero' := inj (by simp only [hz, map_zero])
    map_add' := fun a b => inj (by simp only [hz, map_add])
    map_mul' := fun a b => inj (by simp only [hz, map_mul])
    commutes' := fun a => inj (by rw [hz, y.commutes]; rfl)
  }, hz⟩

theorem etale_fiber_lift_iff [MulAction G (B →ₐ[K] L)]
    (σ : (L ≃ₐ[K] L) →* G) (y : B →ₐ[K] L) (T : Subgroup G)
    (transitive : ∀ z : B →ₐ[K] L, ∃ g : G, g • y = z)
    (stabilizer : ∀ g : G, g ∈ T ↔ g • y = y)
    (action : ∀ ω : L ≃ₐ[K] L, ∀ z : B →ₐ[K] L, ∀ b, ω (z b) = (σ ω • z) b) :
    Nonempty (B →ₐ[K] K) ↔ ∃ g : G, ∀ h ∈ σ.range, g⁻¹ * h * g ∈ T := by
  have key (g h : G) : g⁻¹ * h * g ∈ T ↔ h • g • y = g • y := by
    rw [stabilizer, mul_smul, mul_smul, inv_smul_eq_iff]
  constructor
  · rintro ⟨z⟩
    obtain ⟨g,hg⟩ := transitive ((Algebra.ofId K L).comp z)
    refine ⟨g, ?_⟩
    rintro _ ⟨ω,rfl⟩
    rw [key, hg]
    apply AlgHom.ext
    intro b
    rw [← action]
    exact ω.commutes (z b)
  · rintro ⟨g,hg⟩
    obtain ⟨z,_⟩ := descend_fiber (g • y) (fun ω b => by
      rw [action, (key g (σ ω)).mp (hg _ ⟨ω,rfl⟩)])
    exact ⟨z⟩

end Q473Plus.Cad
