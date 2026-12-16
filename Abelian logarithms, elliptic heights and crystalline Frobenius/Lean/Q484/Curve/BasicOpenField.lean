import Q484.Curve.BasicOpenFinite

namespace Q484.Curve
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {R : Type} [CommRing R] [IsDomain R] (F : Type) [Field F] [Algebra F R]

private theorem section_trdeg_bound {S T : Type} [CommRing S] [IsDomain S] [Algebra F S]
    [Field T] [Algebra F T] (g : S →ₐ[F] T) (hi : Function.Injective g) (hk : Algebra.trdeg F T ≤ 1) :
    Algebra.trdeg F (FractionRing S) ≤ 1 := by
  let φ : FractionRing S →ₐ[F] T := IsFractionRing.liftAlgHom (g := g) hi
  exact (trdeg_le_of_injective φ φ.injective).trans hk

theorem basicOpenTrdeg (b : R) (hb : b ≠ 0)
    (hk : Algebra.trdeg F (FractionRing R) ≤ 1) :
    letI : Algebra F Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := sectionAlgebra (A := Over.mk (chartBase F R)) (PrimeSpectrum.basicOpen b)
    letI := basicOpenDomain b hb
    Algebra.trdeg F (FractionRing Γ(Spec (.of R), PrimeSpectrum.basicOpen b)) ≤ 1 := by
  let U := PrimeSpectrum.basicOpen b
  let X := Over.mk (chartBase F R)
  letI : Algebra F Γ(Spec (.of R), U) := sectionAlgebra (A := X) U
  letI := basicOpenDomain b hb
  let j := algebraMap R (FractionRing R)
  have hj : Function.Injective j := IsFractionRing.injective R _
  let x : Over.mk (fieldSpecMap F (FractionRing R)) ⟶ X :=
    Over.homMk (Spec.map (CommRingCat.ofHom j)) (by
      change Spec.map (CommRingCat.ofHom j) ≫ chartBase F R = fieldSpecMap F (FractionRing R)
      rw [chartBase,← Spec.map_comp,fieldSpecMap]
      apply congrArg Spec.map
      ext a
      exact (IsScalarTower.algebraMap_apply F R (FractionRing R) a).symm)
  have hx : x.left (⊥ : PrimeSpectrum (FractionRing R)) ∈ U :=
    (map_ne_zero_iff j hj).mpr hb
  let g := ambientEval U x hx
  have hg (a : R) : g (affineConst U a) = j a := affineConst_eval j U hx a
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro t ht
    obtain ⟨n,a,ha⟩ := principal_section_fraction b t
    have hzero : a = 0 := by
      apply hj
      rw [← hg,ha,map_mul,ht,mul_zero,map_zero]
    have h0 : affineConst U (0 : R) = 0 := by unfold affineConst; rw [map_zero]
    rw [hzero,h0] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ (principal_section_unit b).ne_zero)
  letI : IsDomain Γ(X.left, U) := basicOpenDomain b hb
  letI : Algebra F Γ(X.left, U) := sectionAlgebra (A := X) U
  exact section_trdeg_bound F g hi hk

end
end Q484.Curve


