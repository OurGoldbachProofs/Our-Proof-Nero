import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter

theorem lift_eval_map {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (x : Bool → R) (p : MvPolynomial Bool R) :
    eval (g ∘ x) (MvPolynomial.map g p) = g (eval x p) := by
  have h : (eval (g ∘ x)).comp (MvPolynomial.map g) = g.comp (eval x) := by
    ext <;> simp
  exact DFunLike.congr_fun h p

/-- If the graph is known on a cofinite set, the rational functions
identify the map at every geometric point of that open. -/
theorem specialize_graph_formula {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (inj : Function.Injective f) (red : R →+* k)
    (P Q : MvPolynomial Bool R) (x : Bool → R) (y : R)
    (eq : f y * eval (f ∘ x) (MvPolynomial.map f Q) =
      eval (f ∘ x) (MvPolynomial.map f P))
    (nz : eval (red ∘ x) (MvPolynomial.map red Q) ≠ 0) :
    red y = eval (red ∘ x) (MvPolynomial.map red P) /
      eval (red ∘ x) (MvPolynomial.map red Q) := by

  rw [lift_eval_map,lift_eval_map,← map_mul] at eq
  apply (eq_div_iff nz).mpr
  rw [lift_eval_map,lift_eval_map,← map_mul,inj eq]

/-- Compare the two geometric maps pointwise on the good part of the
reduction fibre by specializing both coordinates of the same graph. -/
theorem specialize_affine_value {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (inj : Function.Injective f) (red : R →+* k)
    (E : WeierstrassCurve.Affine K) (D : WeierstrassCurve.Affine k)
    (P Q : Bool → MvPolynomial Bool R)
    (u v : E.Point) (z w t : D.Point)
    (x y : Bool → R)
    (hu : affineCoords E u = f ∘ x) (hv : affineCoords E v = f ∘ y)
    (hz : affineCoords D z = red ∘ x) (hw : affineCoords D w = red ∘ y)
    (ha : w ∈ affineOpen D)
    (generic : onGraph E (MvPolynomial.map f ∘ P) (MvPolynomial.map f ∘ Q) u v)
    (special : onGraph D (MvPolynomial.map red ∘ P) (MvPolynomial.map red ∘ Q) z t) :
    w = t := by
  apply affineCoords_inj D ha special.2.2.1
  funext j
  rw [hw,special.2.2.2 j,hz]
  apply specialize_graph_formula f inj red (P j) (Q j) x (y j)
  · have h := (eq_div_iff (generic.2.1 j)).mp (generic.2.2.2 j)
    rw [hu,hv] at h
    exact h
  · have h := special.2.1 j
    rw [hz] at h
    exact h

end Q484.CrystalFull

