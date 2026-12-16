import Q484.Geometry.DualLiftUnique

open CategoryTheory AlgebraicGeometry Q484.Local Q484.Geometry TrivSqZeroExt

namespace Q484.Curve

variable {K R S : Type} [Field K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] {X Y : Over (Spec (.of K))} {f : X ⟶ Y}

private theorem dualLiftUnique.restrictSpec (hf : dualLiftUnique f)
    (i : Spec (.of S) ⟶ X.left) (j : Spec (.of R) ⟶ Y.left)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.hom = chartBase K S) (hj : j ≫ Y.hom = chartBase K R)
    (m : Spec (.of S) ⟶ Spec (.of R)) (hm : m ≫ j = i ≫ f.left)
    (a : Spec (.of K) ⟶ Spec (.of S)) (b : Spec (.of (DualNumber K)) ⟶ Spec (.of R))
    (ha : a ≫ chartBase K S = 𝟙 _) (hb : b ≫ chartBase K R = dualProjection K)
    (hab : dualZeroSection K ≫ b = a ≫ m) :
    ∃! c : Spec (.of (DualNumber K)) ⟶ Spec (.of S),
      dualZeroSection K ≫ c = a ∧ c ≫ m = b ∧ c ≫ chartBase K S = dualProjection K := by
  let x : fieldSource K ⟶ X := Over.homMk (a ≫ i) (by rw [Category.assoc, hi]; exact ha)
  let y : dualFieldSource K ⟶ Y := Over.homMk (b ≫ j) (by rw [Category.assoc, hj]; exact hb)
  obtain ⟨z, ⟨hz, hzf⟩, huniq⟩ := hf x y (by
    apply Over.OverMorphism.ext
    change dualZeroSection K ≫ b ≫ j = (a ≫ i) ≫ f.left
    rw [← Category.assoc, hab, Category.assoc, hm, Category.assoc])
  have hz' : dualZeroSection K ≫ z.left = a ≫ i := congrArg (fun t : fieldSource K ⟶ X => t.left) hz
  have hzf' : z.left ≫ f.left = b ≫ j := congrArg (fun t : dualFieldSource K ⟶ Y => t.left) hzf
  have hr : Set.range z.left ⊆ Set.range i := by
    change Set.range (z.left : Spec (.of (DualNumber K)) ⟶ X.left) ⊆ _
    rw [← dual_zero_range, hz']
    rintro _ ⟨p, rfl⟩
    exact ⟨a p, rfl⟩
  let c := IsOpenImmersion.lift i z.left hr
  have hc : c ≫ i = z.left := IsOpenImmersion.lift_fac i z.left hr
  refine ⟨c, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply (cancel_mono i).mp
    rw [Category.assoc, hc, hz']
  · apply (cancel_mono j).mp
    rw [Category.assoc, hm, ← Category.assoc, hc, hzf']
  · rw [← hi, ← Category.assoc, hc]
    exact Over.w z
  · rintro d ⟨hd, hdm, hdb⟩
    let w : dualFieldSource K ⟶ X :=
      Over.homMk (d ≫ i) (by rw [Category.assoc, hi]; exact hdb)
    have hw : w = z := huniq w (by
      constructor
      · apply Over.OverMorphism.ext
        change dualZeroSection K ≫ d ≫ i = a ≫ i
        rw [← Category.assoc, hd]
      · apply Over.OverMorphism.ext
        change (d ≫ i) ≫ f.left = b ≫ j
        rw [Category.assoc, ← hm, ← Category.assoc, hdm])
    apply (cancel_mono i).mp
    rw [hc]
    exact congrArg (fun t : dualFieldSource K ⟶ X => t.left) hw

theorem dualLiftUnique.affine (hf : dualLiftUnique f)
    (i : Spec (.of S) ⟶ X.left) (j : Spec (.of R) ⟶ Y.left)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hi : i ≫ X.hom = chartBase K S) (hj : j ≫ Y.hom = chartBase K R)
    (g : R →ₐ[K] S) (hg : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ j = i ≫ f.left)
    (φ : S →ₐ[K] K) (u : R →ₐ[K] DualNumber K) (hu : ∀ r, (u r).fst = φ (g r)) :
    ∃! v : S →ₐ[K] DualNumber K, (∀ s, (v s).fst = φ s) ∧ ∀ r, v (g r) = u r := by
  obtain ⟨c, ⟨ha, hb, hc⟩, huniq⟩ := hf.restrictSpec i j hi hj _ hg
    (Spec.map (CommRingCat.ofHom φ.toRingHom)) (Spec.map (CommRingCat.ofHom u.toRingHom))
    (by
      unfold chartBase
      rw [← Spec.map_comp, ← Spec.map_id]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun k => φ.commutes k))
    (by
      unfold chartBase dualProjection
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext fun k => u.commutes k))
    (by
      unfold dualZeroSection
      rw [← Spec.map_comp, ← Spec.map_comp]
      apply congrArg Spec.map
      exact CommRingCat.hom_ext (RingHom.ext hu))
  obtain ⟨d, rfl⟩ := Spec.map_surjective c
  unfold chartBase dualProjection at hc
  unfold dualZeroSection at ha
  rw [← Spec.map_comp] at ha hb hc
  let v : S →ₐ[K] DualNumber K :=
    { d.hom with commutes' := fun k => ConcreteCategory.congr_hom (Spec.map_injective hc) k }
  refine ⟨v, ⟨fun s => ConcreteCategory.congr_hom (Spec.map_injective ha) s,
    fun r => ConcreteCategory.congr_hom (Spec.map_injective hb) r⟩, ?_⟩
  rintro w ⟨hw, hwg⟩
  have he := huniq (Spec.map (CommRingCat.ofHom w.toRingHom)) (by
    unfold dualZeroSection chartBase dualProjection
    refine ⟨?_, ?_, ?_⟩
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hw))
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hwg))
    · rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun k => w.commutes k)))
  exact AlgHom.ext fun s => ConcreteCategory.congr_hom (Spec.map_injective he) s

end Q484.Curve

