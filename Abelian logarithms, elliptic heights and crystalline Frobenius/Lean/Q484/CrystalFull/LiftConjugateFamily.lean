import Q484.CrystalFull.LiftConjugate

namespace Q484.CrystalFull

/- Use a different conjugation for each source, then adjoin all the
resulting coefficients to the original number field at once. -/
set_option maxHeartbeats 1800000 in
theorem descend_conjugate_graphs {K k I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I] [Field k] [DecidableEq K] [DecidableEq k]
    (R : Subring K) (red : R →+* k) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (g : I → (R →+* R)) (σ : I → (K ≃+* K)) (ρ : I → (k ≃+* k))
    (gK : ∀ i, R.subtype.comp (g i) = (σ i).toRingHom.comp R.subtype)
    (gk : ∀ i, red.comp (g i) = (ρ i).toRingHom.comp red)
    (E : I → WeierstrassCurve K) [∀ i, (E i).toAffine.IsElliptic]
    (D : I → WeierstrassCurve k) [∀ i, (D i).toAffine.IsElliptic]
    [∀ i, ((E i).map (σ i).toRingHom).toAffine.IsElliptic]
    [∀ i, ((D i).map (ρ i).toRingHom).toAffine.IsElliptic]
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (b : ∀ i, AddMonoid.End (D i).toAffine.Point)
    (W : I → WeierstrassCurve R) [∀ i, (W i).IsElliptic]
    (T : I → Bool × Bool → MvPolynomial Bool R)
    (generic : ∀ i, (W i).map R.subtype = E i)
    (special : ∀ i, (W i).map red = D i)
    (ga : ∀ i, represents (E i) (MvPolynomial.map R.subtype ∘ T i) (a i))
    (gb : ∀ i, represents (D i) (MvPolynomial.map red ∘ T i) (b i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart R F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart R F))
        (a' : AddMonoid.End ((E i).map (σ i).toRingHom).toAffine.Point)
        (b' : AddMonoid.End ((D i).map (ρ i).toRingHom).toAffine.Point),
        let j := (integralPart R F).subtype
        V.IsElliptic ∧ V.map (R.subtype.comp j) = (E i).map (σ i).toRingHom ∧
        V.map (red.comp j) = (D i).map (ρ i).toRingHom ∧
        represents ((E i).map (σ i).toRingHom) (MvPolynomial.map (R.subtype.comp j) ∘ U) a' ∧
        represents ((D i).map (ρ i).toRingHom) (MvPolynomial.map (red.comp j) ∘ U) b' ∧
        (∀ x, a' (point_conjugacy (σ i) (E i) x) = point_conjugacy (σ i) (E i) (a i x)) ∧
        (∀ x, b' (point_conjugacy (ρ i) (D i) x) = point_conjugacy (ρ i) (D i) (b i x)) := by
  have gc (i : I) := conjugate_fibre R.subtype (g i) (σ i) (gK i) (W i) (T i)
    (E i) (a i) (generic i) (ga i)
  have sc (i : I) := conjugate_fibre red (g i) (ρ i) (gk i) (W i) (T i)
    (D i) (b i) (special i) (gb i)
  choose a' ha ca using fun i => (gc i).2
  choose b' hb cb using fun i => (sc i).2
  letI : ∀ i, ((W i).map (g i)).IsElliptic := fun i =>
    ⟨by rw [WeierstrassCurve.map_Δ]; exact (W i).isUnit_Δ.map (g i)⟩
  obtain ⟨F,hF,hL,h⟩ := descend_specified_graphs R red L
    (fun i => (E i).map (σ i).toRingHom) (fun i => (D i).map (ρ i).toRingHom)
    a' b' (fun i => (W i).map (g i)) (fun i => MvPolynomial.map (g i) ∘ T i)
    (fun i => (gc i).1) (fun i => (sc i).1) ha hb
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨V,U,hV,he,hd,h1,h2⟩ := h i
  exact ⟨V,U,a' i,b' i,hV,he,hd,h1,h2,ca i,cb i⟩

end Q484.CrystalFull

