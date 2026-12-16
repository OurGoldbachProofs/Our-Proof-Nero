import Q484.Crystal.TraceSchemeLocal
import Q484.Crystal.TraceSpecialOpen

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 900000

theorem trace_kernel_local {k D T : Type u} [Field k] [CommRing D] [CommRing T]
    [Algebra k D] [Algebra k T] {X : Scheme.{u}} (b : X ⟶ Spec (.of k))
    (ι : Spec (.of D) ⟶ X) (j : Spec (.of T) ⟶ X) [IsOpenImmersion j]
    (hι : ι ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k D)))
    (hj : j ≫ b = Spec.map (CommRingCat.ofHom (algebraMap k T)))
    (η : D →ₐ[k] k) (o : T →ₐ[k] k)
    (unit : Spec.map (CommRingCat.ofHom η.toRingHom) ≫ ι =
      Spec.map (CommRingCat.ofHom o.toRingHom) ≫ j) :
    ∃ s : D, η s ≠ 0 ∧ ∃ (φ : T →ₐ[k] Localization.Away s)
      (origin : Localization.Away s →+* k),
      (∀ r, origin (algebraMap D (Localization.Away s) r) = η r) ∧
      (∀ t, origin (φ t) = o t) ∧
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ j = traceAway s ≫ ι := by
  obtain ⟨s,hd,π,square,hπ⟩ := traceSchemeLocal (𝟙 (Spec (.of D))) j ι
    (Spec.map (CommRingCat.ofHom η.toRingHom)) (Spec.map (CommRingCat.ofHom o.toRingHom))
    (by rw [Category.id_comp]; exact unit) b (by rw [Category.id_comp]; exact hι) hj
  rw [Category.id_comp] at square
  have hs : η s ≠ 0 := by
    intro e
    apply (PrimeSpectrum.mem_basicOpen s _).mp hd
    change η s ∈ (⊥ : Ideal k)
    exact Ideal.mem_bot.mpr e
  let origin : Localization.Away s →+* k := IsLocalization.Away.lift s (show IsUnit (η.toRingHom s) from
    isUnit_iff_ne_zero.mpr hs)
  have ho (r : D) : origin (algebraMap D (Localization.Away s) r) = η r :=
    IsLocalization.Away.lift_eq s _ r
  have e : Spec.map (CommRingCat.ofHom origin) ≫ traceAway s =
      Spec.map (CommRingCat.ofHom η.toRingHom) := by
    unfold traceAway
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext r
    exact ho r
  refine ⟨s,hs,traceSchemePull π hπ,origin,ho,?_,?_⟩
  · have h : CommRingCat.ofHom (traceSchemePull π hπ).toRingHom ≫
        CommRingCat.ofHom origin = CommRingCat.ofHom o.toRingHom := by
      apply Spec.map_injective
      apply (cancel_mono j).mp
      rw [Spec.map_comp,traceSchemePull_spec,Category.assoc,square,← Category.assoc,e,unit]
    exact fun t => ConcreteCategory.congr_hom h t
  · rw [traceSchemePull_spec,square]

end Q484.Crystal

