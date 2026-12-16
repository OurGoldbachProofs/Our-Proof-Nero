import Mathlib

open Set Filter Topology

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]

/-- For the Zariski topology only continuity of the orbit morphism is
needed, not continuity of multiplication for the product topology. -/
theorem connected_centralizes (M F : Subgroup G) (hm : IsPreconnected (M : Set G))
    (hf : (F : Set G).Finite) (a : G) (_ha : a ∈ F)
    (hc : ContinuousOn (fun g : G => g * a * g⁻¹) (M : Set G))
    (hn : ∀ g ∈ M, g * a * g⁻¹ ∈ F) :
    ∀ g ∈ M, g * a = a * g := by
  let f (g : G) := g * a * g⁻¹
  have hfin : (f '' (M : Set G)).Finite := hf.subset (by
    rintro _ ⟨g, hg, rfl⟩
    exact hn g hg)
  have hp : IsPreconnected (f '' (M : Set G)) := hm.image f hc
  have hsing := hp.isDiscrete_iff_subsingleton.mp hfin.isDiscrete
  intro g hg
  have e : f g = f 1 := hsing ⟨g, hg, rfl⟩ ⟨1, M.one_mem, rfl⟩
  have he : g * a * g⁻¹ = a := by simpa [f] using e
  exact mul_inv_eq_iff_eq_mul.mp he

variable {k L : Type*} [NontriviallyNormedField k] [NormedAddCommGroup L]
  [NormedSpace k L]

/-- Differentiate the centralization of the inner group along curves
with the prescribed adjoint tangents. A centre-free Lie algebra then
forces the automorphism on the fibre to be the identity. -/
theorem fibre_trivial (M F : Subgroup G) (hm : IsPreconnected (M : Set G))
    (hf : (F : Set G).Finite)
    (hc : ∀ a ∈ F, ContinuousOn (fun g : G => g * a * g⁻¹) (M : Set G))
    (hn : ∀ a ∈ F, ∀ g ∈ M, g * a * g⁻¹ ∈ F)
    (A : G → L →L[k] L) (hmul : ∀ a b x, A (a * b) x = A a (A b x))
    (hs : ∀ a ∈ F, Function.Surjective (A a))
    (bracket : L →ₗ[k] L →ₗ[k] L)
    (hl : ∀ a ∈ F, ∀ x y, A a (bracket x y) = bracket (A a x) (A a y))
    (hcentre : ∀ x : L, (∀ y : L, bracket x y = 0) → x = 0)
    (curves : ∀ x : L, ∃ c : k → G, (∀ᶠ t in 𝓝 0, c t ∈ M) ∧
      ∀ y : L, HasDerivAt (fun t => A (c t) y) (bracket x y) (0 : k)) :
    ∀ a ∈ F, ∀ x : L, A a x = x := by
  intro a ha x
  obtain ⟨c, hmem, htan⟩ := curves x
  apply sub_eq_zero.mp
  apply hcentre
  intro z
  obtain ⟨y, rfl⟩ := hs a ha z
  have he : ((A a) ∘ (fun t => A (c t) y)) =ᶠ[𝓝 (0 : k)] (fun t => A (c t) (A a y)) := by
    filter_upwards [hmem] with t ht
    change A a (A (c t) y) = A (c t) (A a y)
    rw [← hmul, ← hmul, connected_centralizes M F hm hf a ha (hc a ha) (hn a ha) _ ht]
  have hder : HasDerivAt (fun t => A (c t) (A a y)) (A a (bracket x y)) (0 : k) :=
    ((A a).hasFDerivAt.comp_hasDerivAt (0 : k) (htan y)).congr_of_eventuallyEq he.symm
  rw [map_sub, LinearMap.sub_apply, ← hl a ha, hder.unique (htan (A a y)), sub_self]

end Q473Plus.Cad
