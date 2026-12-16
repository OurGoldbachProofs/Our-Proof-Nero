import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open KaehlerDifferential WeierstrassCurve
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

theorem pdGen_of_relation (x y : A)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A))
    {a b : A} (hb : IsUnit b) (he : a • D R A x + b • D R A y = 0) :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A x = w := by
  let S := Submodule.span A ({D R A x} : Set (KaehlerDifferential R A))
  have hx : D R A x ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hy : D R A y ∈ S := by
    have h : b • D R A y ∈ S := by
      rw [eq_neg_of_add_eq_zero_right he]
      exact S.neg_mem (S.smul_mem _ hx)
    have ht := S.smul_mem (↑hb.unit⁻¹ : A) h
    simpa [smul_smul] using ht
  have h : ∀ z ∈ Algebra.adjoin R ({x,y} : Set A), D R A z ∈ S := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro t ht
      rcases ht with rfl | ht
      · exact hx
      · obtain rfl : t = y := ht
        exact hy
    · simp
    · intro i j _ _ hi hj
      rw [map_add]
      exact S.add_mem hi hj
    · intro i j _ _ hi hj
      rw [Derivation.leibniz]
      exact S.add_mem (S.smul_mem i hj) (S.smul_mem j hi)
  have htop : ⊤ ≤ S := by
    rw [← span_range_derivation, Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    obtain ⟨t,ht,hu,hzt⟩ := gen z
    rw [show D R A z = hu.unit⁻¹ • (D R A (z*t) - z • D R A t) by
      simp [smul_smul, Units.smul_def]]
    exact S.smul_mem (↑hu.unit⁻¹ : A) (S.sub_mem (h _ hzt) (S.smul_mem z (h _ ht)))
  exact fun m => Submodule.mem_span_singleton.mp (htop (by trivial :
    m ∈ (⊤ : Submodule A (KaehlerDifferential R A))))

theorem pdGen_x (W : WeierstrassCurve.Affine R) {x y : A}
    (h : (W.map (algebraMap R A)).Equation x y)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A))
    (hy : IsUnit (2*y + algebraMap R A W.a₁*x + algebraMap R A W.a₃)) :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A x = w :=
  pdGen_of_relation x y gen hy (weierstrass_differential W h)

theorem pdGen_y (W : WeierstrassCurve.Affine R) {x y : A}
    (h : (W.map (algebraMap R A)).Equation x y)
    (gen : ∀ z : A, ∃ t ∈ Algebra.adjoin R ({x,y} : Set A),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set A))
    (hx : IsUnit (algebraMap R A W.a₁*y -
      (3*x^2 + 2*algebraMap R A W.a₂*x + algebraMap R A W.a₄))) :
    ∀ w : (KaehlerDifferential R A), ∃ c : A, c • D R A y = w :=
  pdGen_of_relation y x (by rw [Set.pair_comm y x]; exact gen) hx
    ((add_comm _ _).trans (weierstrass_differential W h))

end Q484.Crystal

