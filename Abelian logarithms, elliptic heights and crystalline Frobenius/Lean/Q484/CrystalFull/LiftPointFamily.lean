import Q484.CrystalFull.LiftFromPoints
import Q484.CrystalFull.LiftSchemeFamily

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing Filter
universe u

/-- Given the marking of a single lift in Deuring's theorem, the
exceptional set for the affine image on its special fibre is finite. -/
theorem nonzero_at_generic_point {k : Type*} [Field k] [DecidableEq k]
    (C D : WeierstrassCurve k) [C.IsElliptic] [D.IsElliptic]
    (e : D.toAffine.Point ≃+ C.toAffine.Point)
    (α : AddMonoid.End C.toAffine.Point)
    (T : Bool × Bool → MvPolynomial Bool k) (rep : represents C T α) :
    ∀ᶠ y in cofinite, e.symm (α (e y)) ≠ 0 := by
  have h : ∀ᶠ y in cofinite, α y ≠ 0 := by
    unfold represents at rep
    filter_upwards [rep] with y hy
    exact hy.2.2.1
  have hp : ∀ᶠ y in cofinite, α (e y) ≠ 0 := by
    change Set.Finite {y | ¬ α (e y) ≠ 0}
    have fin : Set.Finite {y | ¬ α y ≠ 0} := h
    exact fin.preimage (e.injective.injOn)
  filter_upwards [hp] with y hy
  exact fun he => hy (e.symm.injective (he.trans (map_zero _).symm))

/- Individual lifts are used only on geometric points. The rational
formula on the generic fibre and the rational formula defining the
requested endomorphism are independent. The common integral formula
and good model over a single number field are constructed below. -/
set_option maxHeartbeats 1600000 in
theorem common_field_of_point_lifts {K : Type u} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [DecidableEq K] {I : Type*} [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (C : I → WeierstrassCurve (ResidueField B)) [∀ i, (C i).IsElliptic]
    (α : ∀ i, AddMonoid.End (C i).toAffine.Point)
    (ns : ∀ i (n : ℤ), α i ≠ (n : AddMonoid.End (C i).toAffine.Point))
    (alg : ∀ i, ∃ T, represents (C i) T (α i))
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
    (comm : ∀ i z, e i (red i (a i z)) = α i (e i (red i z))) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, (∀ n : ℤ, ∃ x, a i x ≠ n • x) ∧
        ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
          (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F)),
          let j := (integralPart B.toSubring F).subtype
          V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j) = E i ∧
          V.map ((residue B).comp j) = D i ∧
          represents (E i) (MvPolynomial.map (B.toSubring.subtype.comp j) ∘ U) (a i) ∧
          represents (D i) (MvPolynomial.map ((residue B).comp j) ∘ U)
            ((e i).symm.toAddMonoidHom.comp ((α i).comp (e i).toAddMonoidHom)) := by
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
    (nonzero_at_generic_point (C i) (D i) (e i) (α i) (alg i).choose (alg i).choose_spec)
    (rat i).choose (rat i).choose_spec
  choose T ga gb using both
  obtain ⟨F,hF,hL,h⟩ := descend_specified_graphs B.toSubring (residue B) L E D a b W T he hd ga gb
  refine ⟨F,hF,hL,fun i => ⟨?_,h i⟩⟩
  exact nonscalar_of_reduction (r i) (surj i) (a i) (b i) (agree i)
    (nonscalar_pointwise _ (nonscalar_through_marking (e i) (b i) (α i) (conj i) (ns i)))

end Q484.CrystalFull
