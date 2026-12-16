import Q484.Crystal.PlaneVanish

namespace Q484.CrystalFull

open Q484.Crystal Filter MvPolynomial

variable {R k : Type*} [CommRing R] [Field k]

noncomputable def planeCode (a c : Polynomial R) : MvPolynomial Bool R :=
  toMv a + toMv c * X true

theorem eval_planeCode (f : R →+* k) (a c : Polynomial R) (x : Bool → k) :
    eval x (MvPolynomial.map f (planeCode a c)) =
      (a.map f).eval (x false) + (c.map f).eval (x false) * x true := by
  have h : (MvPolynomial.map f).comp (toMv (B := R)) =
      (toMv (B := k)).comp (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp
    · simp
  have hm (p : Polynomial R) : MvPolynomial.map f (toMv p) = toMv (p.map f) :=
    DFunLike.congr_fun h p
  simp only [planeCode, map_add, map_mul, hm, map_X, toMv_eval, eval_X]

theorem planeCode_eventually (f : R →+* k) (E : WeierstrassCurve.Affine k)
    (a c : Polynomial R) (nz : a.map f ≠ 0 ∨ c.map f ≠ 0) :
    ∀ᶠ z in Filter.cofinite, eval (affineCoords E z) (MvPolynomial.map f (planeCode a c)) ≠ 0 := by
  have bad := plane_finite_bad _ _ (affineCoords_inj E) _ _ (a.map f) (c.map f)
    (affineLinear_degree E) (affineCubic_degree E) nz (affineCoords_curve E)
  have ho : ∀ᶠ z in cofinite, z ∈ affineOpen E := affineOpen_finite E
  filter_upwards [ho, bad.eventually_cofinite_notMem] with z hz hn
  rw [eval_planeCode]
  exact fun he => hn ⟨hz, he⟩

end Q484.CrystalFull
