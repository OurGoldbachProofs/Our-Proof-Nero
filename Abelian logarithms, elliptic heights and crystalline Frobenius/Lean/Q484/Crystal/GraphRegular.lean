import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

abbrev planeCoordinateRing (W : WeierstrassCurve R) :=
  MvPolynomial Bool R ⧸ Ideal.span {planeEquation W}

def planeProjection (W : WeierstrassCurve R) :
    MvPolynomial Bool R →+* planeCoordinateRing W :=
  Ideal.Quotient.mk _

theorem graphRegular (W T : WeierstrassCurve R) (P Q : Bool → MvPolynomial Bool R)
    (h : planeEquation W ∣ planeCleared T (P false) (Q false) (P true) (Q true))
    (f : MvPolynomial Bool R →+* S) (hf : f (planeEquation W) = 0)
    (hq : ∀ i, IsUnit (f (Q i))) :
    ∃ g : planeCoordinateRing T →+* S,
      (∀ r : R, g (planeProjection T (C r)) = f (C r)) ∧
      ∀ i, g (planeProjection T (X i)) * f (Q i) = f (P i) := by
  let t (i : Bool) := f (P i) * ↑(hq i).unit⁻¹
  have ht (i : Bool) : t i * f (Q i) = f (P i) := by
    change f (P i) * ↑(hq i).unit⁻¹ * ↑(hq i).unit = _
    rw [mul_assoc, Units.inv_mul, mul_one]
  let l := eval₂Hom (f.comp C) t
  have lc (r : R) : l (C r) = f (C r) := by simp [l]
  have lx (i : Bool) : l (X i) = t i := by simp [l]
  have hl : l (planeEquation T) = 0 := by
    have he : f (planeCleared T (P false) (Q false) (P true) (Q true)) = 0 := by
      obtain ⟨r,hr⟩ := h
      rw [hr, map_mul, hf, zero_mul]
    apply ((hq false).pow 3 |>.mul ((hq true).pow 2)).mul_left_cancel
    rw [mul_zero, ← he]
    simp only [planeEquation, planeCleared, map_sub, map_add, map_mul, map_pow,
      map_one, lx, lc, ← ht]
    ring
  let g := Ideal.Quotient.lift (Ideal.span {planeEquation T}) l (by
    intro x hx
    obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hx
    rw [hr, map_mul, hl, zero_mul])
  refine ⟨g, ?_, ?_⟩
  · intro r
    change l (C r) = _
    exact lc r
  · intro i
    change l (X i) * _ = _
    rw [lx, ht]

theorem graphRegularAway (W T : WeierstrassCurve R) (P Q : Bool → MvPolynomial Bool R)
    (h : planeEquation W ∣ planeCleared T (P false) (Q false) (P true) (Q true))
    [Algebra (planeCoordinateRing W) S]
    [IsLocalization.Away (planeProjection W (Q false * Q true)) S] :
    let f := (algebraMap (planeCoordinateRing W) S).comp (planeProjection W)
    ∃ g : planeCoordinateRing T →+* S,
      (∀ r : R, g (planeProjection T (C r)) = f (C r)) ∧
      ∀ i, g (planeProjection T (X i)) * f (Q i) = f (P i) := by
  intro f
  apply graphRegular W T P Q h f
  · have he : planeProjection W (planeEquation W) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simp [f, he]
  · have hu : IsUnit (f (Q false * Q true)) :=
      IsLocalization.map_units S
        (⟨planeProjection W (Q false * Q true), 1, pow_one _⟩ :
          Submonoid.powers (planeProjection W (Q false * Q true)))
    rw [map_mul, IsUnit.mul_iff] at hu
    intro i
    cases i
    · exact hu.1
    · exact hu.2

theorem graphRegular_unique (T : WeierstrassCurve R) (P Q : Bool → MvPolynomial Bool R)
    (f : MvPolynomial Bool R →+* S) (hq : ∀ i, IsUnit (f (Q i)))
    (g g' : planeCoordinateRing T →+* S)
    (hg : ∀ r : R, g (planeProjection T (C r)) = f (C r))
    (hg' : ∀ r : R, g' (planeProjection T (C r)) = f (C r))
    (hx : ∀ i, g (planeProjection T (X i)) * f (Q i) = f (P i))
    (hx' : ∀ i, g' (planeProjection T (X i)) * f (Q i) = f (P i)) : g = g' := by
  have he : g.comp (planeProjection T) = g'.comp (planeProjection T) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (hg r).trans (hg' r).symm
    · intro i
      exact (hq i).mul_right_cancel ((hx i).trans (hx' i).symm)
  apply RingHom.ext
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun he p

theorem graphRegular_specialize {k : Type*} [Field k]
    (T : WeierstrassCurve R) (P Q : Bool → MvPolynomial Bool R)
    (f : MvPolynomial Bool R →+* S) (hq : ∀ i, IsUnit (f (Q i)))
    (g : planeCoordinateRing T →+* S)
    (hx : ∀ i, g (planeProjection T (X i)) * f (Q i) = f (P i))
    (z : S →+* k) (i : Bool) :
    z (g (planeProjection T (X i))) = z (f (P i)) / z (f (Q i)) := by
  apply (eq_div_iff ((hq i).map z).ne_zero).mpr
  rw [← map_mul, hx]

end
end Q484.Crystal
