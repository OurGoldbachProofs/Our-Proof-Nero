import Q484.CrystalFull.LiftPointFamily
import Q484.CrystalFull.LiftCorrectMark
import Q484.CrystalFull.LiftConjugateFamily

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter
universe u

/- Each lift comes with its own residue embedding. The curves, graphs,
and linear markings are corrected before taking the common field. -/
set_option maxHeartbeats 3800000 in
theorem common_field_corrected_point_lifts {K : Type u} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [DecidableEq K] {I : Type*} [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (C : I → WeierstrassCurve (ResidueField B)) [∀ i, (C i).IsElliptic]
    (α : ∀ i, AddMonoid.End (C i).toAffine.Point)


    (W : I → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, (W i).map B.toSubring.subtype = E i)
    (hd : ∀ i, (W i).map (residue B) = D i)
    (e : ∀ i, (D i).toAffine.Point ≃+ (C i).toAffine.Point)
    (a : ∀ i, AddMonoid.End (E i).toAffine.Point)
    (rat : ∀ i, ∃ T, represents (E i) T (a i))
    (red : ∀ i, (E i).toAffine.Point → (D i).toAffine.Point)
    (res : ∀ i, TracePointResidue (B := ↥B) B.toSubring.subtype (residue B) (E i) (D i) (red i))
    (comm : ∀ i z, e i (red i (a i z)) = α i (e i (red i z))) 
    {k : Type*} [Field k] (u₀ : I → (k →+* ResidueField B)) (v : k →+* ResidueField B)
    (G : I → WeierstrassCurve k) (H : I → Bool × Bool → MvPolynomial Bool k)
    (Y : I → WeierstrassCurve (ResidueField B)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (hC : ∀ i, (G i).map (u₀ i) = C i) (hY : ∀ i, (G i).map v = Y i)
    (hα : ∀ i, represents (C i) (MvPolynomial.map (u₀ i) ∘ H i) (α i))
    (hβ : ∀ i, represents (Y i) (MvPolynomial.map v ∘ H i) (β i))
    (lin : ∀ i, traceLinearCoords (e i))
    (g : I → (B →+* B)) (σ : I → (K ≃+* K)) (ρ : I → (ResidueField B ≃+* ResidueField B))
    (gK : ∀ i, B.toSubring.subtype.comp (g i) = (σ i).toRingHom.comp B.toSubring.subtype)
    (gk : ∀ i, (residue B).comp (g i) = (ρ i).toRingHom.comp (residue B))
    (matchEmb : ∀ i, (ρ i).toRingHom.comp (u₀ i) = v)
    [∀ i, ((E i).map (σ i).toRingHom).toAffine.IsElliptic]
    [∀ i, ((D i).map (ρ i).toRingHom).toAffine.IsElliptic] :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
        (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F))
        (a' : AddMonoid.End ((E i).map (σ i).toRingHom).toAffine.Point)
        (b' : AddMonoid.End ((D i).map (ρ i).toRingHom).toAffine.Point),
        let j := (integralPart B.toSubring F).subtype
        V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = (E i).map (σ i).toRingHom ∧
        V.map ((residue B).comp j) = (D i).map (ρ i).toRingHom ∧
        represents ((E i).map (σ i).toRingHom) (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) a' ∧
        represents ((D i).map (ρ i).toRingHom) (MvPolynomial.map ((residue B).comp j) ∘ U) b' ∧
        ∃ f : ((D i).map (ρ i).toRingHom).toAffine.Point ≃+ (Y i).toAffine.Point,
          traceLinearCoords f ∧ ∀ x, f (b' x) = β i (f x) := by
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : ∀ i, Infinite (E i).toAffine.Point := fun i => infinite_affine_points (E i).toAffine
  let b (i : I) : AddMonoid.End (D i).toAffine.Point :=
    (e i).symm.toAddMonoidHom.comp ((α i).comp (e i).toAddMonoidHom)
  have conj (i : I) (x) : e i (b i x) = α i (e i x) := (e i).apply_symm_apply _
  choose r surj hr using fun i => trace_valuation_reduction_of_model B (W i) (E i) (D i)
    (he i).symm (hd i).symm
  have agree (i : I) (x) : r i (a i x) = b i (r i x) := by
    have same : (r i : (E i).toAffine.Point → (D i).toAffine.Point) = red i :=
      TracePointResidue.unique (B := ↥B) B.toSubring.subtype (residue B) (hr i) (res i)
    apply (e i).injective
    rw [conj,same,comm]
  have both (i : I) := integral_graph_of_point_reduction B (E i) (D i) (r i) (surj i)
    (affine_reduction_of_residue (R := ↥B) _ _ _ _ _ (hr i)) (a i) (b i) (agree i)
    (nonzero_at_generic_point (C i) (D i) (e i) (α i) _ (hα i))
    (rat i).choose (rat i).choose_spec
  choose T ga gb using both
  haveI : ∀ i, Infinite (Y i).toAffine.Point := fun i => infinite_affine_points (Y i).toAffine
  obtain ⟨F,hF,hL,h⟩ := descend_conjugate_graphs B.toSubring (residue B) L g σ ρ gK gk
    E D a b W T he hd ga gb
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨V,U,a',b',hV,gen,sp,ha,hb,ca,cb⟩ := h i
  obtain ⟨f,hf,cf⟩ := corrected_linear_marking (G i) (H i) (u₀ i) v (ρ i) (matchEmb i)
    (C i) (Y i) (hC i) (hY i) (α i) (β i) (hα i) (hβ i) (D i) (e i) (lin i)
    (b i) b' (conj i) cb
  exact ⟨V,U,a',b',hV,gen,sp,ha,hb,f,hf,cf⟩

end Q484.CrystalFull
