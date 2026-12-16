import Q484.Crystal.TraceSchemePull
import Q484.Crystal.TracePrincipalCover

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B R T k : Type u} [CommRing B] [CommRing R] [CommRing T] [Field k]
    [Algebra B R] [Algebra B T] {X Y : Scheme.{u}}

noncomputable def traceAway (d : R) : Spec (.of (Localization.Away d)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away d)))

theorem traceAway_mem (d : R) (z : PrimeSpectrum (Localization.Away d)) :
    traceAway d z ∈ PrimeSpectrum.basicOpen d := by
  apply (PrimeSpectrum.mem_basicOpen d _).mpr
  change algebraMap R (Localization.Away d) d ∉ z.asIdeal
  intro hz
  have hu : IsUnit (algebraMap R (Localization.Away d) d) :=
    IsLocalization.map_units (Localization.Away d) (⟨d,Submonoid.mem_powers d⟩ : Submonoid.powers d)
  exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu)

theorem traceSchemeLocal (i : Spec (.of R) ⟶ X)
    (j : Spec (.of T) ⟶ Y) [IsOpenImmersion j] (f : X ⟶ Y)
    (v : Spec (.of k) ⟶ Spec (.of R)) (w : Spec (.of k) ⟶ Spec (.of T))
    (hv : v ≫ i ≫ f = w ≫ j) (b : Y ⟶ Spec (.of B))
    (hi : i ≫ f ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B R)))
    (hj : j ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B T))) :
    ∃ d : R, v (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d ∧
      ∃ π : Spec (.of (Localization.Away d)) ⟶ Spec (.of T),
        π ≫ j = traceAway d ≫ i ≫ f ∧
        π ≫ Spec.map (CommRingCat.ofHom (algebraMap B T)) =
          Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away d))) := by
  let U := (i ≫ f) ⁻¹ᵁ j.opensRange
  have hp : v (⊥ : PrimeSpectrum k) ∈ U := by
    refine ⟨w (⊥ : PrimeSpectrum k), ?_⟩
    exact congrArg (fun g : Spec (.of k) ⟶ Y => g (⊥ : PrimeSpectrum k)) hv.symm
  obtain ⟨d,hd,hle⟩ := trace_principal_cover (R := R) _ U hp
  have hr : Set.range (traceAway d ≫ i ≫ f) ⊆ Set.range j := by
    rintro _ ⟨z,rfl⟩
    exact hle (traceAway_mem d z)
  let π := IsOpenImmersion.lift j (traceAway d ≫ i ≫ f) hr
  have he : π ≫ j = traceAway d ≫ i ≫ f := IsOpenImmersion.lift_fac _ _ _
  refine ⟨d,hd,π,he,?_⟩
  rw [← hj, ← Category.assoc, he, Category.assoc, Category.assoc, hi]
  unfold traceAway
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext a
  exact (IsScalarTower.algebraMap_apply B R (Localization.Away d) a).symm

theorem traceAway_point (v : Spec (.of k) ⟶ Spec (.of R)) (d : R)
    (hd : v (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d) :
    (Spec.preimage v).hom d ≠ 0 ∧
      ∃ u : Spec (.of k) ⟶ Spec (.of (Localization.Away d)), u ≫ traceAway d = v := by
  have hn : (Spec.preimage v).hom d ≠ 0 := by
    have hm : Spec.map (Spec.preimage v) (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen d := by
      rw [Spec.map_preimage]
      exact hd
    intro he
    apply (PrimeSpectrum.mem_basicOpen d _).mp hm
    change (Spec.preimage v).hom d ∈ (⊥ : Ideal k)
    exact Ideal.mem_bot.mpr he
  have hu := isUnit_iff_ne_zero.mpr hn
  let g : Localization.Away d →+* k := IsLocalization.Away.lift d hu
  refine ⟨hn,Spec.map (CommRingCat.ofHom g),?_⟩
  unfold traceAway
  rw [← Spec.map_comp]
  have e : CommRingCat.ofHom (algebraMap R (Localization.Away d)) ≫ CommRingCat.ofHom g =
      Spec.preimage v := by
    ext r
    exact IsLocalization.Away.lift_eq d hu r
  rw [e,Spec.map_preimage]

end Q484.Crystal
