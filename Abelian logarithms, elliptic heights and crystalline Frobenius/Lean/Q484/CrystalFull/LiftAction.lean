import Q484.CrystalFull.LiftScheme
import Q484.Crystal.TraceCanonicalAction

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing
universe u

theorem nonscalar_through_marking {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (b : AddMonoid.End G) (a : AddMonoid.End H)
    (conj : ∀ x, e (b x) = a (e x))
    (ns : ∀ n : ℤ, a ≠ (n : AddMonoid.End H)) :
    ∀ n : ℤ, b ≠ (n : AddMonoid.End G) := by
  intro n h
  apply ns n
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have step : a (e x) = (n : AddMonoid.End H) (e x) := by
    rw [← conj,h,AddMonoid.End.intCast_apply,AddMonoid.End.intCast_apply,map_zsmul]
  exact step

set_option maxHeartbeats 2500000 in
theorem generic_graph_of_integral_action {K : Type u} [Field K] [IsAlgClosed K] [DecidableEq K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (W : WeierstrassCurve.Affine B)
    (E : WeierstrassCurve K) [E.IsElliptic]
    (D : WeierstrassCurve (ResidueField B)) [D.IsElliptic]
    (he : E = W.map B.toSubring.subtype) (hd : D = W.map (residue B))
    (b : AddMonoid.End D.toAffine.Point)
    (ns : ∀ n : ℤ, b ≠ (n : AddMonoid.End D.toAffine.Point))
    {X : Scheme.{u}} (j : Spec (.of W.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (p : X ⟶ Spec (.of ↥B)) (o : Spec (.of ↥B) ⟶ X) [IsClosedImmersion o]
    (sectionO : o ≫ p = 𝟙 _)
    (outside : Disjoint (Set.range o) (Set.range j))
    (cover : Set.range o ∪ Set.range j = Set.univ)
    (hj : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap B W.CoordinateRing)))
    (m : X ⟶ X) (hm : m ≫ p = p) (zero : o ≫ m = o)
    (add : (Spec (.of K) ⟶ X) → (Spec (.of K) ⟶ X) → (Spec (.of K) ⟶ X))
    (law : ∀ P Q, (traceCanonicalChart B.toSubring.subtype W j E he o outside).point (P+Q) =
      add ((traceCanonicalChart B.toSubring.subtype W j E he o outside).point P)
        ((traceCanonicalChart B.toSubring.subtype W j E he o outside).point Q))
    (hom : ∀ P Q : Spec (.of K) ⟶ X,
      P ≫ p = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
      Q ≫ p = Spec.map (CommRingCat.ofHom B.toSubring.subtype) →
      add P Q ≫ m = add (P ≫ m) (Q ≫ m))
    (spec : ∀ P, (traceCanonicalChart (residue B) W j D hd o outside).point P ≫ m =
      (traceCanonicalChart (residue B) W j D hd o outside).point (b P)) :
    ∃ (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool B),
      represents E (MvPolynomial.map B.toSubring.subtype ∘ T) a ∧
      represents D (MvPolynomial.map (residue B) ∘ T) b := by
  obtain ⟨a,gen,_⟩ := trace_canonical_action (B := ↥B) B.toSubring.subtype W W j j E E
    he he o o outside outside cover m p sectionO zero (by rw [hm,hj]) hj add add law law
    (fun P Q hP hQ => hom P Q (by rwa [hm] at hP) (by rwa [hm] at hQ))
  obtain ⟨T,ga,gb⟩ := graph_of_scheme_endomorphism B W E D he hd a b ns j p o outside hj m hm gen spec
  exact ⟨a,T,ga,gb⟩

end Q484.CrystalFull

