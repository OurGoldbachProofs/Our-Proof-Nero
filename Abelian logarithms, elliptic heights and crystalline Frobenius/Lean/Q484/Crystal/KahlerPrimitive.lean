import Q484.Crystal.KahlerRefine

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u

structure PrimitiveSystem (R : Type*) [CommRing R] (X Y : Type u)
    [CommRing X] [CommRing Y] [Algebra R X] [Algebra R Y] (J : Type*) where
  f : J → X →ₐ[R] Y
  pull : J → Ω[X⁄R] →ₗ[R] Ω[Y⁄R]
  integral : J → J → Ω[X⁄R] →ₗ[R] Y
  pull_D : ∀ i x, pull i (D R X x) = D R Y (f i x)
  dI : ∀ i j w, D R Y (integral i j w) = pull j w - pull i w
  Id : ∀ i j x, integral i j (D R X x) = f j x - f i x
  triangle : ∀ i j k w, integral i k w = integral i j w + integral j k w

variable (R : Type*) [CommRing R] (B C T U V S : Type u)
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  (L M J : Type*)

structure PrimitiveCover where
  left : PrimitiveSystem R B U L
  right : PrimitiveSystem R C V M
  both : PrimitiveSystem R T S J
  l : L → J
  r : M → J
  lf : ∀ i x, both.f (l i) (algebraMap B T x) = algebraMap U S (left.f i x)
  rf : ∀ j y, both.f (r j) (algebraMap C T y) = algebraMap V S (right.f j y)
  lp : ∀ i x, both.pull (l i) (KaehlerDifferential.map R R B T x) =
    KaehlerDifferential.map R R U S (left.pull i x)
  rp : ∀ j y, both.pull (r j) (KaehlerDifferential.map R R C T y) =
    KaehlerDifferential.map R R V S (right.pull j y)
  li : ∀ i k x, both.integral (l i) (l k) (KaehlerDifferential.map R R B T x) =
    algebraMap U S (left.integral i k x)
  ri : ∀ j m y, both.integral (r j) (r m) (KaehlerDifferential.map R R C T y) =
    algebraMap V S (right.integral j m y)

namespace PrimitiveCover
variable {R B C T U V S L M J} (P : PrimitiveCover R B C T U V S L M J)
  (i : L) (j : M)

/-- The overlap coordinate here has differential left minus right. -/
def oneMap : ((Ω[B⁄R] × Ω[C⁄R]) × T) →ₗ[R] ((Ω[U⁄R] × Ω[V⁄R]) × S) where
  toFun z := ((P.left.pull i z.1.1,P.right.pull j z.1.2),
    P.both.f (P.l i) z.2 - P.both.integral (P.l i) (P.r j)
      (KaehlerDifferential.map R R C T z.1.2))
  map_add' x y := by simp [sub_add_sub_comm]
  map_smul' a x := by
    have h : KaehlerDifferential.map R R C T (a • x.1.2) =
        a • KaehlerDifferential.map R R C T x.1.2 :=
      map_smul ((KaehlerDifferential.map R R C T).restrictScalars R) a x.1.2
    simp [h, smul_sub]

theorem one_next (x : Ω[B⁄R]) (y : Ω[C⁄R]) (z : T) :
    kahlerTotalNext R U V S (P.oneMap i j ((x,y),z)) =
      P.both.pull (P.l i) (kahlerTotalNext R B C T ((x,y),z)) := by
  change KaehlerDifferential.map R R U S (P.left.pull i x) -
    KaehlerDifferential.map R R V S (P.right.pull j y) -
    D R S (P.both.f (P.l i) z - P.both.integral (P.l i) (P.r j)
      (KaehlerDifferential.map R R C T y)) =
    P.both.pull (P.l i) (KaehlerDifferential.map R R B T x -
      KaehlerDifferential.map R R C T y - D R T z)
  rw [map_sub, P.both.dI, map_sub, map_sub, P.both.pull_D, P.lp, P.rp]
  abel

theorem one_boundary (x : B) (y : C) :
    P.oneMap i j (kahlerTotalD R B C T (x,y)) =
      kahlerTotalD R U V S (P.left.f i x,P.right.f j y) := by
  change ((P.left.pull i (D R B x), P.right.pull j (D R C y)),
    P.both.f (P.l i) (algebraMap B T x - algebraMap C T y) -
      P.both.integral (P.l i) (P.r j) (KaehlerDifferential.map R R C T (D R C y))) =
    ((D R U (P.left.f i x), D R V (P.right.f j y)),
      algebraMap U S (P.left.f i x) - algebraMap V S (P.right.f j y))
  rw [P.left.pull_D, P.right.pull_D, KaehlerDifferential.map_D, P.both.Id,
    map_sub, P.lf, P.rf]
  congr 1
  abel

def cycles : LinearMap.ker (kahlerTotalNext R B C T) →ₗ[R]
    LinearMap.ker (kahlerTotalNext R U V S) :=
  ((P.oneMap i j).comp (LinearMap.ker (kahlerTotalNext R B C T)).subtype).codRestrict _
    (by
      rintro ⟨⟨⟨x,y⟩,z⟩,h⟩
      change kahlerTotalNext R B C T ((x,y),z) = 0 at h
      change kahlerTotalNext R U V S (P.oneMap i j ((x,y),z)) = 0
      rw [P.one_next, h, map_zero])

def classes :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) →ₗ[R]
    (LinearMap.ker (kahlerTotalNext R U V S) ⧸
      cechBoundaries (kahlerTotalD R U V S) _ (kahlerTotalSquare R U V S)) :=
  (cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)).mapQ _
    (P.cycles i j) (by
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨(P.left.f i x,P.right.f j y), Subtype.ext (P.one_boundary i j x y).symm⟩)

theorem change_lift (k : L) (m : M) (x : Ω[B⁄R]) (y : Ω[C⁄R]) (z : T)
    (h : kahlerTotalNext R B C T ((x,y),z) = 0) :
    P.oneMap k m ((x,y),z) - P.oneMap i j ((x,y),z) =
      kahlerTotalD R U V S (P.left.integral i k x, P.right.integral j m y) := by
  change KaehlerDifferential.map R R B T x - KaehlerDifferential.map R R C T y -
    D R T z = 0 at h
  have he := P.both.Id (P.l i) (P.l k) z
  rw [← sub_eq_zero.mp h, map_sub, P.li] at he
  apply Prod.ext
  · change (P.left.pull k x - P.left.pull i x, P.right.pull m y - P.right.pull j y) =
      (D R U (P.left.integral i k x),D R V (P.right.integral j m y))
    rw [P.left.dI, P.right.dI]
  · change P.both.f (P.l k) z - P.both.integral (P.l k) (P.r m)
        (KaehlerDifferential.map R R C T y) -
      (P.both.f (P.l i) z - P.both.integral (P.l i) (P.r j)
        (KaehlerDifferential.map R R C T y)) =
      algebraMap U S (P.left.integral i k x) - algebraMap V S (P.right.integral j m y)
    have ht := (P.both.triangle (P.l i) (P.l k) (P.r m)
      (KaehlerDifferential.map R R C T y)).symm.trans
      (P.both.triangle (P.l i) (P.r j) (P.r m) (KaehlerDifferential.map R R C T y))
    rw [P.ri] at ht
    linear_combination -he - ht

theorem classes_independent (k : L) (m : M) : P.classes k m = P.classes i j := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ w =>
    change Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R U V S) _
      (kahlerTotalSquare R U V S)) (P.cycles k m w) = Submodule.Quotient.mk (P.cycles i j w)
    rw [Submodule.Quotient.eq]
    obtain ⟨⟨⟨x,y⟩,z⟩,h⟩ := w
    exact ⟨(P.left.integral i k x,P.right.integral j m y),
      Subtype.ext (P.change_lift i j k m x y z h).symm⟩

def homologyMap :
    (curveCech R B C T).homology →ₗ[R] (curveCech R U V S).homology :=
  (curveCechForms R U V S).symm.toLinearMap.comp
    ((P.classes i j).comp (curveCechForms R B C T).toLinearMap)

theorem homology_independent (k : L) (m : M) :
    P.homologyMap k m = P.homologyMap i j := by
  unfold homologyMap
  rw [P.classes_independent i j k m]

end PrimitiveCover
end
end Q484.Crystal
