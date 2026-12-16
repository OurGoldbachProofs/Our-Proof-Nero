import Q473Plus.Surface.Small
import Q473Plus.Surface.OpenImage

namespace Q473Plus.Surface
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {K L G : Type*} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem eventual_field (ρ : (L ≃ₐ[K] L) →* G) (cont : Continuous ρ)
    (op : IsOpen (ρ.range : Set G))
    (D c a b v w e f q : ℤ_[p]) (m : ℕ)
    (he : (v^2-D*w^2)*e = 1) (hf : D*f = 1) (hq : 2*q = 1) (hc : c ∣ (p : ℤ_[p])^m)
    (exp : Module.End ℤ_[p] (Fin 4 → ℤ_[p]) → G)
    (exp' : Matrix (Fin 4) (Fin 4) ℤ_[p] → G) (small : ContinuousAt exp' 0) (zero : exp' 0 = 1)
    (U Z : ℕ → Subgroup G)
    (laws : ∀ᶠ j : ℕ in atTop,
      let t := (p : ℤ_[p])^m
      (∀ᶠ g in 𝓝 (1 : G), ∃ N : Module.End ℤ_[p] (Fin 4 → ℤ_[p]),
        standardSimLie N ∧ exp ((p : ℤ_[p])^(j+6*m) • N) = g) ∧
      (∀ T : Module.End ℤ_[p] (Fin 4 → ℤ_[p]), standardLie T → ∀ s : ℤ_[p],
        exp ((p : ℤ_[p])^(j+6*m) • (T + s • LinearMap.id)) =
          exp ((p : ℤ_[p])^(j+6*m) • T) * exp (((p : ℤ_[p])^(j+6*m)*s) • LinearMap.id)) ∧
      (∀ g : G, g ∈ U j ↔ ∃ M ∈ scaledF D t c a b p j, exp' M = g) ∧
      (∀ hj : 4*m ≤ j, ∀ M, ∀ hM : M ∈ scaledF D t c a b p j,
        exp (frameAction (symplecticBasis D t v w e f q (pow_ne_zero m (NeZero.ne (p : ℤ_[p]))) he hf hq)
          M (scaled_preserves D c a b p v w m j hj hM)) = exp' M) ∧
      (∀ s : ℤ_[p], exp (((p : ℤ_[p])^j*s) • LinearMap.id) ∈ Z j) ∧ Z j ≤ Subgroup.center G) :
    ∀ᶠ j : ℕ in atTop, ∃ E : IntermediateField K L, FiniteDimensional K E ∧
      E.fixingSubgroup.map ρ = (U j ⊔ Z j) ⊓ ρ.range ∧
      ∀ n, closedLayer (E.fixingSubgroup.map ρ) (n+1) = closedLayer (U j) (n+1) := by
  filter_upwards [laws,scaled_eventually exp' small zero _ op,eventually_ge_atTop (4*m)]
    with j hj hsmall depth
  obtain ⟨chart,scalar,mem,compat,center,central⟩ := hj
  apply surface_field ρ cont (U j) (Z j) central
  · intro g hg
    obtain ⟨M,hM,rfl⟩ := (mem g).mp hg
    exact hsmall _ _ _ _ _ M hM
  · apply surface_open D c a b (p : ℤ_[p]) v w e f q m j depth (NeZero.ne _) he hf hq hc
      exp chart scalar _ _ _ center
    intro M hM
    rw [compat depth M hM]
    exact (mem _).mpr ⟨M,hM,rfl⟩

end Q473Plus.Surface
