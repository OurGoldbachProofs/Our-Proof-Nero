import Q484.Criterion.Mixed

open CategoryTheory AlgebraicGeometry

namespace Q484.Mixed

universe u

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- A rational point determines every map from an integral proper scheme
to an affine scheme. Universal closedness suffices. -/
theorem proper_to_affine [IsIntegral X] [IsAffine Y]
    (π : X ⟶ Spec (CommRingCat.of k)) [UniversallyClosed π]
    (e : Spec (CommRingCat.of k) ⟶ X) (he : e ≫ π = 𝟙 _)
    (g : X ⟶ Y) : g = π ≫ e ≫ g := by
  have fieldΓ := isField_of_universallyClosed k π
  have hsplit := congrArg (fun r => Scheme.Hom.appTop r) he
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at hsplit
  haveI := fieldΓ.nontrivial
  have hinj : Function.Injective e.appTop.hom := by
    intro a b hab
    by_contra hne
    obtain ⟨c, hc⟩ := fieldΓ.mul_inv_cancel (sub_ne_zero.mpr hne)
    have h := congrArg e.appTop.hom hc
    rw [map_mul, map_sub, hab, sub_self, zero_mul, map_one] at h
    have h' := congrArg π.appTop.hom h
    rw [map_zero, map_one] at h'
    exact zero_ne_one h'
  apply ext_of_isAffine
  have h : g.appTop ≫ e.appTop = (π ≫ e ≫ g).appTop ≫ e.appTop := by
    simp only [Scheme.Hom.comp_appTop, Category.assoc, hsplit, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro a
  exact hinj (ConcreteCategory.congr_hom h a)

/-- Algebraic realization of the quotient graph is the only descent
input here. The target represents the quotient by the vertical fiber. -/
theorem mixed_goursat_affine {A T : Type*} [CommGroup A] [CommGroup T]
    [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of k)) [UniversallyClosed π]
    (x : A → (Spec (CommRingCat.of k) ⟶ X)) (hx : ∀ a, x a ≫ π = 𝟙 _)
    (H : Subgroup (A × T))
    (left : ∀ a : A, ∃ t : T, (a, t) ∈ H)
    (right : ∀ t : T, ∃ a : A, (a, t) ∈ H)
    [IsAffine Y] (g : X ⟶ Y) (j : T → (Spec (CommRingCat.of k) ⟶ Y))
    (fiber : ∀ t, j t = j 1 → ((1 : A), t) ∈ H)
    (descend : ∀ a t, (a, t) ∈ H → x a ≫ g = j t) : H = ⊤ := by
  apply Q484.Criterion.mixed_goursat_top H left right
  intro K f graph a
  obtain ⟨t, ht⟩ := left a
  have h : j t = j 1 := calc
    j t = x a ≫ g := (descend a t ht).symm
    _ = x a ≫ π ≫ x 1 ≫ g := congrArg (fun r => x a ≫ r)
      (proper_to_affine π (x 1) (hx 1) g)
    _ = x 1 ≫ g := by rw [← Category.assoc, hx, Category.id_comp]
    _ = j 1 := descend 1 1 H.one_mem
  exact (graph a t ht).trans ((graph 1 t (fiber t h)).symm.trans (map_one f))

end Q484.Mixed
