import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u
variable {R : Type*} [CommRing R]

namespace PrimitiveSystem
variable {X Y Z : Type u} [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R X] [Algebra R Y] [Algebra R Z] {J K : Type*}
  (P : PrimitiveSystem R X Y J) (Q : PrimitiveSystem R Y Z K)

theorem interchange (i j : J) (k m : K) (w : Ω[X⁄R]) :
    Q.integral k m (P.pull j w) - Q.integral k m (P.pull i w) =
      Q.f m (P.integral i j w) - Q.f k (P.integral i j w) := by
  rw [← map_sub, ← P.dI, Q.Id]

def compose : PrimitiveSystem R X Z (J × K) where
  f a := (Q.f a.2).comp (P.f a.1)
  pull a := (Q.pull a.2).comp (P.pull a.1)
  integral a b := (Q.f a.2).toLinearMap.comp (P.integral a.1 b.1) +
    (Q.integral a.2 b.2).comp (P.pull b.1)
  pull_D a x := by simp only [LinearMap.comp_apply, AlgHom.comp_apply, P.pull_D, Q.pull_D]
  dI a b w := by
    change D R Z (Q.f a.2 (P.integral a.1 b.1 w) + Q.integral a.2 b.2 (P.pull b.1 w)) =
      Q.pull b.2 (P.pull b.1 w) - Q.pull a.2 (P.pull a.1 w)
    rw [map_add, ← Q.pull_D, P.dI, map_sub, Q.dI]
    abel
  Id a b x := by
    change Q.f a.2 (P.integral a.1 b.1 (D R X x)) +
      Q.integral a.2 b.2 (P.pull b.1 (D R X x)) =
      Q.f b.2 (P.f b.1 x) - Q.f a.2 (P.f a.1 x)
    rw [P.Id, P.pull_D, Q.Id, map_sub]
    abel
  triangle a b c w := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [P.triangle a.1 b.1 c.1, Q.triangle a.2 b.2 c.2, map_add]
    linear_combination (norm := abel) P.interchange Q b.1 c.1 a.2 b.2 w

end PrimitiveSystem

namespace PrimitiveCover
variable {B C T U V S X Y Z : Type u}
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [CommRing X] [CommRing Y] [CommRing Z]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra R X] [Algebra R Y] [Algebra R Z]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra X Z] [Algebra Y Z] [IsScalarTower R X Z] [IsScalarTower R Y Z]
  {L M J H N K : Type*} (P : PrimitiveCover R B C T U V S L M J)
  (Q : PrimitiveCover R U V S X Y Z H N K)

def compose : PrimitiveCover R B C T X Y Z (L × H) (M × N) (J × K) where
  left := P.left.compose Q.left
  right := P.right.compose Q.right
  both := P.both.compose Q.both
  l a := (P.l a.1,Q.l a.2)
  r a := (P.r a.1,Q.r a.2)
  lf a x := by simp only [PrimitiveSystem.compose, AlgHom.comp_apply, P.lf, Q.lf]
  rf a x := by simp only [PrimitiveSystem.compose, AlgHom.comp_apply, P.rf, Q.rf]
  lp a x := by simp only [PrimitiveSystem.compose, LinearMap.comp_apply, P.lp, Q.lp]
  rp a x := by simp only [PrimitiveSystem.compose, LinearMap.comp_apply, P.rp, Q.rp]
  li a b w := by
    simp only [PrimitiveSystem.compose, LinearMap.add_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, P.li, P.lp, Q.lf, Q.li, map_add]
  ri a b w := by
    simp only [PrimitiveSystem.compose, LinearMap.add_apply, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, P.ri, P.rp, Q.rf, Q.ri, map_add]

variable (i : L) (j : M) (k : H) (m : N)

theorem compose_one (z : ((Ω[B⁄R] × Ω[C⁄R]) × T)) :
    (P.compose Q).oneMap (i,k) (j,m) z = Q.oneMap k m (P.oneMap i j z) := by
  simp only [oneMap, compose, PrimitiveSystem.compose, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.comp_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    map_sub, P.rp, sub_add_eq_sub_sub]

theorem compose_classes :
    (P.compose Q).classes (i,k) (j,m) = (Q.classes k m).comp (P.classes i j) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    have h : (P.compose Q).cycles (i,k) (j,m) z = Q.cycles k m (P.cycles i j z) :=
      Subtype.ext (P.compose_one Q i j k m z.val)
    exact congrArg (Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R X Y Z) _
      (kahlerTotalSquare R X Y Z))) h

theorem compose_homology :
    (P.compose Q).homologyMap (i,k) (j,m) = (Q.homologyMap k m).comp (P.homologyMap i j) := by
  apply LinearMap.ext
  intro x
  simp only [homologyMap, P.compose_classes Q i j k m, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

end PrimitiveCover

variable (R) (B C T U V S : Type u)
  [CommRing B] [CommRing C] [CommRing T] [CommRing U] [CommRing V] [CommRing S]
  [Algebra R B] [Algebra R C] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R S]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  [Algebra U S] [Algebra V S] [IsScalarTower R U S] [IsScalarTower R V S]
  [Algebra B U] [Algebra C V] [Algebra T S]
  [IsScalarTower R B U] [IsScalarTower R C V] [IsScalarTower R T S]
  [Algebra B S] [Algebra C S] [IsScalarTower R B S] [IsScalarTower R C S]
  [IsScalarTower B T S] [IsScalarTower C T S] [IsScalarTower B U S] [IsScalarTower C V S]

def restrictionSystem : PrimitiveSystem R B U Unit where
  f _ := IsScalarTower.toAlgHom R B U
  pull _ := (KaehlerDifferential.map R R B U).restrictScalars R
  integral _ _ := 0
  pull_D _ x := KaehlerDifferential.map_D R R B U x
  dI _ _ w := by simp
  Id _ _ x := by simp
  triangle _ _ _ w := by simp

def restrictionCover : PrimitiveCover R B C T U V S Unit Unit Unit where
  left := restrictionSystem R B U
  right := restrictionSystem R C V
  both := restrictionSystem R T S
  l := id
  r := id
  lf _ x := by
    change algebraMap T S (algebraMap B T x) = algebraMap U S (algebraMap B U x)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rf _ x := by
    change algebraMap T S (algebraMap C T x) = algebraMap V S (algebraMap C V x)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  lp _ x := forms_square R B T U S x
  rp _ y := forms_square R C T V S y
  li _ _ x := (map_zero (algebraMap U S)).symm
  ri _ _ y := (map_zero (algebraMap V S)).symm

theorem restrictionCover_classes :
    (restrictionCover R B C T U V S).classes () () = refineClasses R B C T U V S := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    have h : (restrictionCover R B C T U V S).cycles () () z = refineCycles R B C T U V S z := by
      apply Subtype.ext
      change ((KaehlerDifferential.map R R B U z.val.1.1, KaehlerDifferential.map R R C V z.val.1.2),
          algebraMap T S z.val.2 - 0) = _
      rw [sub_zero]
      rfl
    exact congrArg (Submodule.Quotient.mk (p := cechBoundaries (kahlerTotalD R U V S) _
      (kahlerTotalSquare R U V S))) h

theorem restrictionCover_homology :
    (restrictionCover R B C T U V S).homologyMap () () = curveRefine R B C T U V S := by
  unfold PrimitiveCover.homologyMap curveRefine
  rw [restrictionCover_classes]

end
end Q484.Crystal
