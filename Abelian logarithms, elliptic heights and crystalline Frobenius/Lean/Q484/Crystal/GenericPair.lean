import Q484.Crystal.GraphExtension

namespace Q484.Crystal
open Filter MvPolynomial

variable {G H : Type*} [AddCommGroup G] [Infinite G] [AddCommGroup H]

theorem generic_pair_extension (f : G → H)
    (hf : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f (x+y) = f x + f y) :
    ∃! F : G →+ H, ∀ᶠ x in cofinite, F x = f x := by
  let U := {x | ∀ᶠ y in cofinite, f (x+y) = f x + f y}
  have hu : Uᶜ.Finite := hf
  obtain ⟨F,hF,_⟩ := partial_hom_cofinite U hu f (fun _ hx => hx)
  have he : ∀ᶠ x in cofinite, F x = f x := by
    filter_upwards [hf] with x hx
    exact hF x hx
  refine ⟨F,he,?_⟩
  intro g hg
  ext x
  have h : ∀ᶠ y in cofinite, g y = F y := by
    filter_upwards [hg,he] with y h1 h2
    exact h1.trans h2.symm
  have hs : ∀ᶠ y in cofinite, g (x+y) = F (x+y) := by
    have hb : {y | ¬ g y = F y}.Finite := h
    exact hb.preimage ((show Set.InjOn (fun y : G => x+y) Set.univ from
      fun _ _ _ _ e => add_left_cancel e).mono (Set.subset_univ _))
  obtain ⟨y,hy,hxy⟩ := (h.and hs).exists
  rw [map_add, map_add, hy] at hxy
  exact add_right_cancel hxy

variable {k : Type*} [Field k] [DecidableEq k] [IsAlgClosed k] [Infinite k]

theorem affine_generic_zero (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (P : MvPolynomial Bool k)
    (h : ∀ᶠ z in cofinite, eval (affineCoords E z) P = 0) :
    ∀ z ∈ affineOpen E, eval (affineCoords E z) P = 0 := by
  let : Infinite E.Point := infinite_affine_points E
  have ho : ∀ᶠ z in cofinite, z ∈ affineOpen E := affineOpen_finite E
  obtain ⟨A,B,he⟩ := plane_normal_form (affineLinear E) (affineCubic E) P
  by_cases hn : A ≠ 0 ∨ B ≠ 0
  · have bad := plane_finite_bad _ _ (affineCoords_inj E) _ _ A B
      (affineLinear_degree E) (affineCubic_degree E) hn (affineCoords_curve E)
    have avoid : ∀ᶠ z in cofinite, z ∉ {z | z ∈ affineOpen E ∧
        A.eval (affineCoords E z false) + B.eval (affineCoords E z false) *
        affineCoords E z true = 0} := bad.eventually_cofinite_notMem
    obtain ⟨z,hz,ha,hb⟩ := (h.and (ho.and avoid)).exists
    exact False.elim (hb ⟨ha,(he _ (affineCoords_curve E z ha)).symm.trans hz⟩)
  · push Not at hn
    intro z hz
    rw [he _ (affineCoords_curve E z hz), hn.1, hn.2]
    simp

/-- Use a possibly different regular chart for the homomorphism at each point.
Only agreement on a cofinite set and the value at the chosen point are required. -/
theorem affine_generic_pair_extension (E : WeierstrassCurve.Affine k) [E.IsElliptic]
    (P Q : Bool → MvPolynomial Bool k) (f : E.Point → E.Point)
    (hf : ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, f (x+y) = f x + f y)
    (hg : ∀ᶠ x in cofinite, onGraph E P Q x (f x))
    (chart : ∀ F : AddMonoid.End E.Point, (∀ᶠ x in cofinite, F x = f x) →
      ∀ x y, onGraph E P Q x y → ∃ A B, onGraph E A B x (F x) ∧
        ∀ᶠ z in cofinite, onGraph E A B z (F z)) :
    ∃! F : AddMonoid.End E.Point, ∀ x y, onGraph E P Q x y → F x = y := by
  let : Infinite E.Point := infinite_affine_points E
  obtain ⟨F,hF,hu⟩ := generic_pair_extension f hf
  refine ⟨F,?_,?_⟩
  · intro x y hxy
    obtain ⟨A,B,hx,hz⟩ := chart F hF x y hxy
    apply affineCoords_inj E hx.2.2.1 hxy.2.2.1
    funext i
    have he : ∀ᶠ z in cofinite, eval (affineCoords E z) (A i * Q i - P i * B i) = 0 := by
      filter_upwards [hF,hg,hz] with z h1 h2 h3
      change onGraph E A B z (F z) at h3
      rw [h1] at h3
      rw [map_sub,map_mul,map_mul,sub_eq_zero]
      exact (div_eq_div_iff (h3.2.1 i) (h2.2.1 i)).mp
        ((h3.2.2.2 i).symm.trans (h2.2.2.2 i))
    have h := affine_generic_zero E _ he x hxy.1
    rw [map_sub,map_mul,map_mul,sub_eq_zero] at h
    rw [hx.2.2.2 i,hxy.2.2.2 i]
    exact (div_eq_div_iff (hx.2.1 i) (hxy.2.1 i)).mpr h
  · intro g h
    apply hu g
    filter_upwards [hg] with x hx
    exact h x _ hx

end Q484.Crystal
