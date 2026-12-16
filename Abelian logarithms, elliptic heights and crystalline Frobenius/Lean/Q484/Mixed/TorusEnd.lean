import Q484.Mixed.Laurent
import Q484.Mixed.SchemeTorus

open CategoryTheory AlgebraicGeometry

namespace Q484.Mixed
noncomputable section
variable {K Idx : Type} [Field K]

set_option backward.isDefEq.respectTransparency false in
theorem torus_point_comp_spec (y : Idx → Kˣ)
    (φ : torusRing K Idx →ₐ[K] torusRing K Idx) :
    schemeTorusPoints K K Idx y ≫ algebraSpecPoint K _ _ φ =
      algebraSpecPoint K _ _ ((torusPoint y).comp φ) := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (torusPoint (K := K) y).toRingHom) ≫
    Spec.map (CommRingCat.ofHom φ.toRingHom) = _
  rw [← Spec.map_comp]
  rfl

/-- Constant map to the identity section, written on coordinate algebras. -/
def torus_one_map (K Idx : Type) [Field K] : schemeTorus K Idx ⟶ schemeTorus K Idx :=
  algebraSpecPoint K (torusRing K Idx) (torusRing K Idx)
    ((Algebra.ofId K (torusRing K Idx)).comp (torusPoint (1 : Idx → Kˣ)))

theorem torus_one_map_apply (y : Idx → Kˣ) :
    schemeTorusPoints K K Idx y ≫ torus_one_map K Idx = schemeTorusPoints K K Idx 1 := by
  unfold torus_one_map
  rw [torus_point_comp_spec]
  apply congrArg (algebraSpecPoint K (torusRing K Idx) K)
  apply AlgHom.ext
  intro f
  exact (torusPoint (K := K) y).commutes (torusPoint (K := K) (1 : Idx → Kˣ) f)

variable [Fintype Idx]

/-- Testing the pullbacks of Laurent functions on the positive powers
determines the whole scheme morphism, over an arbitrary field. -/
theorem torus_end_ext (g h : schemeTorus K Idx ⟶ schemeTorus K Idx)
    (x : Idx → Kˣ)
    (hind : ∀ z : Idx → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (he : ∀ n : ℕ, 0 < n →
      schemeTorusPoints K K Idx (x ^ n) ≫ g = schemeTorusPoints K K Idx (x ^ n) ≫ h) :
    g = h := by
  obtain ⟨φ, rfl⟩ := (algebraSpecPoint_bijective K (torusRing K Idx)
    (torusRing K Idx)).surjective g
  obtain ⟨ψ, rfl⟩ := (algebraSpecPoint_bijective K (torusRing K Idx)
    (torusRing K Idx)).surjective h
  apply congrArg (algebraSpecPoint K (torusRing K Idx) (torusRing K Idx))
  apply AlgHom.ext
  intro f
  apply sub_eq_zero.mp
  apply laurent_cyclic_dense x hind
  intro n hn
  have e := he n hn
  rw [torus_point_comp_spec, torus_point_comp_spec] at e
  have hs := (algebraSpecPoint_bijective K (torusRing K Idx) K).injective e
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun hs f)

theorem torus_end_constant (g : schemeTorus K Idx ⟶ schemeTorus K Idx)
    (F : (Idx → Kˣ) →* (Idx → Kˣ))
    (hF : ∀ y, schemeTorusPoints K K Idx y ≫ g = schemeTorusPoints K K Idx (F y))
    (x : Idx → Kˣ)
    (hind : ∀ z : Idx → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (hx : F x = 1) : g = torus_one_map K Idx := by
  apply torus_end_ext g _ x hind
  intro n _
  rw [hF, map_pow, hx, one_pow, torus_one_map_apply]

theorem torus_end_kill (g : schemeTorus K Idx ⟶ schemeTorus K Idx)
    (F : (Idx → Kˣ) →* (Idx → Kˣ))
    (hF : ∀ y, schemeTorusPoints K K Idx y ≫ g = schemeTorusPoints K K Idx (F y))
    (x : Idx → Kˣ)
    (hind : ∀ z : Idx → ℤ, (∏ i, (x i : K) ^ z i) = 1 → z = 0)
    (hx : F x = 1) (y : Idx → Kˣ) : F y = 1 := by
  apply (schemeTorusPoints K K Idx).injective
  rw [← hF, torus_end_constant g F hF x hind hx, torus_one_map_apply]

end
end Q484.Mixed
