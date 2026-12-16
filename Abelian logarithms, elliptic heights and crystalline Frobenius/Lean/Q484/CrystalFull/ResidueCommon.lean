import Q484.CrystalFull.ResiduePoint
import Q484.CrystalFull.LiftCorrected

namespace Q484.CrystalFull

/- The same correction on both fibres. The graph over the common number
field represents the conjugate on geometric points and specializes coefficient
by coefficient to the given marked graph. -/
set_option maxHeartbeats 800000 in
theorem corrected_common_endomorphisms {K k l I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [DecidableEq K] [Finite I] [Field k] [Field l]
    (R : Subring K) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (red : R →+* l) (u : I → (k →+* l)) (v : k →+* l)
    (g : I → (K ≃+* K)) (gR : I → (R →+* R))
    (restrict : ∀ i, R.subtype.comp (gR i) = (g i).toRingHom.comp R.subtype)
    (adjust : ∀ i x r, red r = u i x → red (gR i r) = v x)
    (W : I → WeierstrassCurve R) [∀ i, (W i).IsElliptic]
    (T : I → Bool × Bool → MvPolynomial Bool R)
    (C : I → WeierstrassCurve k) (D : I → Bool × Bool → MvPolynomial Bool k)
    (hW : ∀ i, (W i).map red = (C i).map (u i))
    (hT : ∀ i j, MvPolynomial.map red (T i j) = MvPolynomial.map (u i) (D i j))
    (E : I → WeierstrassCurve K) [∀ i, (E i).toAffine.IsElliptic]
    [∀ i, ((E i).map (g i).toRingHom).toAffine.IsElliptic]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (generic : ∀ i, (W i).map R.subtype = E i)
    (graph : ∀ i, represents (E i) (MvPolynomial.map R.subtype ∘ T i) (a i))
    (ns : ∀ i (n : ℤ), ∃ x, a i x ≠ n • x) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F))
        (b : AddMonoid.End ((E i).map (g i).toRingHom).toAffine.Point),
        V.IsElliptic ∧
        V.map (R.subtype.comp (integralPart R F).subtype) = (E i).map (g i).toRingHom ∧
        V.map (red.comp (integralPart R F).subtype) = (C i).map v ∧
        (∀ j, MvPolynomial.map (red.comp (integralPart R F).subtype) (U j) =
          MvPolynomial.map v (D i j)) ∧
        represents ((E i).map (g i).toRingHom)
          (MvPolynomial.map (R.subtype.comp (integralPart R F).subtype) ∘ U) b ∧
        (∀ x, b (point_conjugacy (g i) (E i) x) = point_conjugacy (g i) (E i) (a i x)) ∧
        ∀ n : ℤ, ∃ y, b y ≠ n • y := by
  obtain ⟨F,hF,hL,h⟩ := corrected_common_models R L red u v gR adjust W T C D hW hT
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨V,U,hV,hw,ht,hc,hd⟩ := h i
  obtain ⟨b,hb,comm⟩ := represents_conjugate_strong (g i) (E i) _ (a i) (graph i)
  refine ⟨V,U,b,hV,?_,hc,hd,?_,comm,fun n => ?_⟩
  · rw [← WeierstrassCurve.map_map,hw,WeierstrassCurve.map_map,restrict,
      ← WeierstrassCurve.map_map,generic]
  · have eq : MvPolynomial.map (R.subtype.comp (integralPart R F).subtype) ∘ U =
        fun j => MvPolynomial.map (g i).toRingHom ((MvPolynomial.map R.subtype ∘ T i) j) := by
      funext j
      simp only [Function.comp_apply]
      rw [← MvPolynomial.map_map,ht,MvPolynomial.map_map,restrict,
        ← MvPolynomial.map_map]
    rw [eq]
    exact hb
  · obtain ⟨x,hx⟩ := ns i n
    refine ⟨point_conjugacy (g i) (E i) x,fun he => hx ?_⟩
    apply (point_conjugacy (g i) (E i)).injective
    rw [← comm,map_zsmul,he]

end Q484.CrystalFull

