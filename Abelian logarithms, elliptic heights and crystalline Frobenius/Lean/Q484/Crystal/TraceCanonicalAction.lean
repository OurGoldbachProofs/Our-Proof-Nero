import Q484.Crystal.TraceCanonicalCover
import Q484.Crystal.TraceClosedPointFactor
import Q484.Crystal.TraceChartRange

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2500000

theorem trace_canonical_action {B L : Type u} [CommRing B] [Field L] [DecidableEq L]
    (i : B →+* L) (Z N : WeierstrassCurve.Affine B)
    {X Y : Scheme.{u}} (j : Spec (.of Z.CoordinateRing) ⟶ X) [IsOpenImmersion j]
    (k : Spec (.of N.CoordinateRing) ⟶ Y) [IsOpenImmersion k]
    (E V : WeierstrassCurve L) [E.IsElliptic] [V.IsElliptic]
    (he : E = Z.map i) (hv : V = N.map i)
    (o : Spec (.of B) ⟶ X) (o' : Spec (.of B) ⟶ Y) [IsClosedImmersion o']
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range k))
    (cover : Set.range o' ∪ Set.range k = Set.univ)
    (m : X ⟶ Y) (b : Y ⟶ Spec (.of B)) (sectionO : o' ≫ b = 𝟙 _)
    (zero : o ≫ m = o')
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B Z.CoordinateRing)))
    (hk : k ≫ b = Spec.map (CommRingCat.ofHom (algebraMap B N.CoordinateRing)))
    (addX : (Spec (.of L) ⟶ X) → (Spec (.of L) ⟶ X) → (Spec (.of L) ⟶ X))
    (addY : (Spec (.of L) ⟶ Y) → (Spec (.of L) ⟶ Y) → (Spec (.of L) ⟶ Y))
    (source : ∀ P Q, (traceCanonicalChart i Z j E he o ho).point (P+Q) =
      addX ((traceCanonicalChart i Z j E he o ho).point P)
        ((traceCanonicalChart i Z j E he o ho).point Q))
    (target : ∀ P Q, (traceCanonicalChart i N k V hv o' ho').point (P+Q) =
      addY ((traceCanonicalChart i N k V hv o' ho').point P)
        ((traceCanonicalChart i N k V hv o' ho').point Q))
    (hom : ∀ P Q : Spec (.of L) ⟶ X, P ≫ m ≫ b = Spec.map (CommRingCat.ofHom i) →
      Q ≫ m ≫ b = Spec.map (CommRingCat.ofHom i) →
      addX P Q ≫ m = addY (P ≫ m) (Q ≫ m)) :
    ∃! q : E.toAffine.Point →+ V.toAffine.Point, ∀ P,
      (traceCanonicalChart i Z j E he o ho).point P ≫ m =
        (traceCanonicalChart i N k V hv o' ho').point (q P) := by
  let C := traceCanonicalChart i Z j E he o ho
  let D := traceCanonicalChart i N k V hv o' ho'
  have hbase (P) : C.point P ≫ m ≫ b = Spec.map (CommRingCat.ofHom i) :=
    trace_canonical_over i Z j E he o ho (m ≫ b)
      (by rw [← Category.assoc,zero,sectionO]) hj P
  have ex (P) : ∃ x, D.point x = C.point P ≫ m := by
    apply ExistsUnique.exists
    apply trace_canonical_cover i N k V hv o' ho' b sectionO hk
    · rw [Category.assoc,hbase]
    · exact (trace_chart_range k o' cover (C.point P ≫ m)).imp_left
        (trace_closed_point_factor o' _)
  choose f hf using ex
  have hf0 : f 0 = 0 := by
    apply D.faithful
    rw [hf]
    unfold C D
    rw [trace_canonical_zero,trace_canonical_zero,Category.assoc,zero]
  have hplus (P Q) : f (P+Q) = f P + f Q := by
    apply D.faithful
    rw [hf]
    change (traceCanonicalChart i Z j E he o ho).point (P+Q) ≫ m =
      (traceCanonicalChart i N k V hv o' ho').point (f P + f Q)
    rw [source,target,hom _ _ (hbase P) (hbase Q)]
    exact congrArg₂ addY (hf P).symm (hf Q).symm
  refine ⟨{toFun := f, map_zero' := hf0, map_add' := hplus},fun P => (hf P).symm,?_⟩
  intro g hg
  exact AddMonoidHom.ext fun P => D.faithful ((hg P).symm.trans (hf P).symm)

end Q484.Crystal


