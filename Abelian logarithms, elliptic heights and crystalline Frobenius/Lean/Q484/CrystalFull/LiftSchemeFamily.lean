import Q484.CrystalFull.LiftAction
import Q484.CrystalFull.LiftValuation
import Q484.CrystalFull.LiftFamily
import Q484.Crystal.InfPoints

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
universe u

theorem nonscalar_pointwise {G : Type*} [AddCommGroup G] (a : AddMonoid.End G)
    (h : ∀ n : ℤ, a ≠ (n : AddMonoid.End G)) :
    ∀ n : ℤ, ∃ x, a x ≠ n • x := by
  intro n
  by_contra! eq
  have step (x : G) : a x = (n : AddMonoid.End G) x := by
    rw [AddMonoid.End.intCast_apply,eq]
  exact h n (AddMonoidHom.ext step)

/- Start with individual integral scheme endomorphisms and the specified
identifications of the special fibres. All finite-field and characteristic-zero
coordinate choices are made within one fixed valued algebraic closure. -/
set_option maxHeartbeats 2500000 in
theorem common_field_of_integral_endomorphisms {K : Type u} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K] [DecidableEq K] {I : Type*} [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (C : I → WeierstrassCurve (ResidueField B)) [∀ i, (C i).IsElliptic]
    (α : ∀ i, AddMonoid.End (C i).toAffine.Point)
    (ns : ∀ i (n : ℤ), α i ≠ (n : AddMonoid.End (C i).toAffine.Point))
    (W : I → WeierstrassCurve B) [∀ i, (W i).IsElliptic]
    (E : I → WeierstrassCurve K) [∀ i, (E i).IsElliptic]
    (D : I → WeierstrassCurve (ResidueField B)) [∀ i, (D i).IsElliptic]
    (he : ∀ i, E i = (W i).map B.toSubring.subtype)
    (hd : ∀ i, D i = (W i).map (residue B))
    (e : ∀ i, (D i).toAffine.Point ≃+ (C i).toAffine.Point)
    (X : I → Scheme.{u})
    (j : ∀ i, Spec (.of (W i).toAffine.CoordinateRing) ⟶ X i) [∀ i, IsOpenImmersion (j i)]
    (p : ∀ i, X i ⟶ Spec (.of ↥B)) (o : ∀ i, Spec (.of ↥B) ⟶ X i)
    [∀ i, IsClosedImmersion (o i)]
    (sectionO : ∀ i, o i ≫ p i = 𝟙 _)
    (outside : ∀ i, Disjoint (Set.range (o i)) (Set.range (j i)))
    (cover : ∀ i, Set.range (o i) ∪ Set.range (j i) = Set.univ)
    (hj : ∀ i, j i ≫ p i = Spec.map (CommRingCat.ofHom (algebraMap B (W i).toAffine.CoordinateRing)))
    (m : ∀ i, X i ⟶ X i) (hm : ∀ i, m i ≫ p i = p i) (zero : ∀ i, o i ≫ m i = o i)
    (add : ∀ i, (Spec (.of K) ⟶ X i) → (Spec (.of K) ⟶ X i) → (Spec (.of K) ⟶ X i))
    (law : ∀ i P Q,
      let c := traceCanonicalChart B.toSubring.subtype (W i).toAffine (j i) (E i) (he i) (o i) (outside i)
      c.point (P+Q) = add i (c.point P) (c.point Q))
    (hom : ∀ i (P Q : Spec (.of K) ⟶ X i),
      P ≫ p i = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
      Q ≫ p i = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
      add i P Q ≫ m i = add i (P ≫ m i) (Q ≫ m i))
    (spec : ∀ i P,
      let c := traceCanonicalChart (residue B) (W i).toAffine (j i) (D i) (hd i) (o i) (outside i)
      c.point P ≫ m i = c.point ((e i).symm (α i (e i P)))) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ (a : AddMonoid.End (E i).toAffine.Point)
        (r : (E i).toAffine.Point →+ (D i).toAffine.Point),
        (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ Function.Surjective r ∧
        affineReduction B.toSubring.subtype (residue B) (E i).toAffine (D i).toAffine r ∧
        (∀ z, e i (r (a z)) = α i (e i (r z))) ∧
        ∃ (V : WeierstrassCurve (integralPart B.toSubring F))
          (U : Bool × Bool → MvPolynomial Bool (integralPart B.toSubring F)),
          let j' := (integralPart B.toSubring F).subtype
          V.IsElliptic ∧ V.map (B.toSubring.subtype.comp j') = E i ∧
          V.map ((residue B).comp j') = D i ∧
          represents (E i) (MvPolynomial.map (B.toSubring.subtype.comp j') ∘ U) a ∧
          represents (D i) (MvPolynomial.map ((residue B).comp j') ∘ U)
            ((e i).symm.toAddMonoidHom.comp ((α i).comp (e i).toAddMonoidHom)) := by
  haveI : IsAlgClosed (ResidueField B) := trace_residue_closed B
  haveI : ∀ i, Infinite (D i).toAffine.Point := fun i => infinite_affine_points (D i).toAffine
  let b (i : I) : AddMonoid.End (D i).toAffine.Point :=
    (e i).symm.toAddMonoidHom.comp ((α i).comp (e i).toAddMonoidHom)
  have conj (i : I) (x) : e i (b i x) = α i (e i x) := (e i).apply_symm_apply _
  have hb (i : I) := nonscalar_through_marking (e i) (b i) (α i) (conj i) (ns i)
  choose a T ga gb using fun i => generic_graph_of_integral_action B (W i).toAffine
    (E i) (D i) (he i) (hd i) (b i) (hb i) (j i) (p i) (o i) (sectionO i)
    (outside i) (cover i) (hj i) (m i) (hm i) (zero i) (add i) (law i) (hom i) (spec i)
  choose r surj red using fun i => reduction_chart_exists B (W i) (E i) (D i) (he i).symm (hd i).symm
  obtain ⟨F,hF,hL,h⟩ := common_field_and_nonscalar B.toSubring (residue B)
    (fun x : B => (residue_ne_zero_iff_isUnit x).mp) L E D a b
    (fun i => nonscalar_pointwise _ (hb i)) r surj red
    (fun i => ⟨W i,T i,inferInstance,(he i).symm,(hd i).symm,ga i,gb i⟩)
  refine ⟨F,hF,hL,fun i => ⟨a i,r i,(h i).2.1,surj i,red i,fun z => ?_,(h i).2.2⟩⟩
  rw [(h i).1,conj]

end Q484.CrystalFull

