import Q484.Crystal.KahlerDeRham

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential
universe u
set_option maxHeartbeats 2400000

variable (R R' : Type u) [CommRing R] [CommRing R'] [Algebra R R']
    (B C T B' C' T' : Type u)
    [CommRing B] [CommRing C] [CommRing T] [CommRing B'] [CommRing C'] [CommRing T']
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra R B'] [Algebra R C'] [Algebra R T']
    [Algebra R' B'] [Algebra R' C'] [Algebra R' T']
    [Algebra B B'] [Algebra C C'] [Algebra T T']
    [IsScalarTower R B B'] [IsScalarTower R C C'] [IsScalarTower R T T']
    [IsScalarTower R R' B'] [IsScalarTower R R' C'] [IsScalarTower R R' T']

def traceScalarDifferential : Ω[B⁄R] →ₛₗ[algebraMap R R'] Ω[B'⁄R'] where
  toFun := KaehlerDifferential.map R R' B B'
  map_add' := map_add _
  map_smul' r w := by
    change KaehlerDifferential.map R R' B B' (r • w) =
      algebraMap R R' r • KaehlerDifferential.map R R' B B' w
    rw [← algebraMap_smul B r, map_smul, ← algebraMap_smul B' (algebraMap R B r),
      ← algebraMap_smul B' (algebraMap R R' r), ← IsScalarTower.algebraMap_apply R B B',
      ← IsScalarTower.algebraMap_apply R R' B']

def traceScalarOne :
    ((Ω[B⁄R] × Ω[C⁄R]) × T) →ₛₗ[algebraMap R R'] ((Ω[B'⁄R'] × Ω[C'⁄R']) × T') where
  toFun z := ((traceScalarDifferential R R' B B' z.1.1,
    traceScalarDifferential R R' C C' z.1.2), algebraMap T T' z.2)
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.mk_add_mk]
  map_smul' r z := by
    apply Prod.ext
    · exact Prod.ext ((traceScalarDifferential R R' B B').map_smulₛₗ r z.1.1)
        ((traceScalarDifferential R R' C C').map_smulₛₗ r z.1.2)
    · change algebraMap T T' (r • z.2) = algebraMap R R' r • algebraMap T T' z.2
      rw [Algebra.smul_def, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R T T', ← IsScalarTower.algebraMap_apply R R' T']

variable [Algebra B T] [Algebra C T] [Algebra B' T'] [Algebra C' T']
    [IsScalarTower R B T] [IsScalarTower R C T]
    [IsScalarTower R' B' T'] [IsScalarTower R' C' T']
    (left : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
    (right : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y))

include left in
theorem trace_scalar_square (w : Ω[B⁄R]) :
    KaehlerDifferential.map R R' T T' (KaehlerDifferential.map R R B T w) =
      KaehlerDifferential.map R' R' B' T' (KaehlerDifferential.map R R' B B' w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,rfl⟩ := hx
    simp only [KaehlerDifferential.map_D,left]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul a x _ hx =>
    rw [map_smul, ← algebraMap_smul T a, map_smul,
      ← algebraMap_smul T' (algebraMap B T a), left, hx,
      map_smul, ← algebraMap_smul B' a, map_smul, algebraMap_smul]

include left right in
theorem trace_scalar_boundary (x : B) (y : C) :
    traceScalarOne R R' B C T B' C' T' (kahlerTotalD R B C T (x,y)) =
      kahlerTotalD R' B' C' T' (algebraMap B B' x,algebraMap C C' y) := by
  change ((KaehlerDifferential.map R R' B B' (D R B x),
    KaehlerDifferential.map R R' C C' (D R C y)),
    algebraMap T T' (algebraMap B T x - algebraMap C T y)) =
    ((D R' B' (algebraMap B B' x), D R' C' (algebraMap C C' y)),
      algebraMap B' T' (algebraMap B B' x) - algebraMap C' T' (algebraMap C C' y))
  rw [KaehlerDifferential.map_D,KaehlerDifferential.map_D,map_sub,left,right]

include left right in
theorem trace_scalar_next (w : (Ω[B⁄R] × Ω[C⁄R]) × T) :
    kahlerTotalNext R' B' C' T' (traceScalarOne R R' B C T B' C' T' w) =
    KaehlerDifferential.map R R' T T' (kahlerTotalNext R B C T w) := by
  change KaehlerDifferential.map R' R' B' T' (KaehlerDifferential.map R R' B B' w.1.1) -
    KaehlerDifferential.map R' R' C' T' (KaehlerDifferential.map R R' C C' w.1.2) -
    D R' T' (algebraMap T T' w.2) = KaehlerDifferential.map R R' T T'
      (KaehlerDifferential.map R R B T w.1.1 - KaehlerDifferential.map R R C T w.1.2 - D R T w.2)
  rw [map_sub,map_sub,KaehlerDifferential.map_D,
    trace_scalar_square R R' B T B' T' left,trace_scalar_square R R' C T C' T' right]

def traceScalarCycles (l : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
    (r : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y)) :
    LinearMap.ker (kahlerTotalNext R B C T) →ₛₗ[algebraMap R R']
      LinearMap.ker (kahlerTotalNext R' B' C' T') :=
  ((traceScalarOne R R' B C T B' C' T').comp (LinearMap.ker (kahlerTotalNext R B C T)).subtype).codRestrict _
    (by
      intro z
      change kahlerTotalNext R' B' C' T' (traceScalarOne R R' B C T B' C' T' z.val) = 0
      rw [trace_scalar_next R R' B C T B' C' T' l r,LinearMap.mem_ker.mp z.property,map_zero])

def traceScalarClasses (l : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
    (r : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y)) :
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) →ₛₗ[algebraMap R R']
    (LinearMap.ker (kahlerTotalNext R' B' C' T') ⧸
      cechBoundaries (kahlerTotalD R' B' C' T') _ (kahlerTotalSquare R' B' C' T')) :=
  (cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)).mapQ _
    (traceScalarCycles R R' B C T B' C' T' l r) (by
      rintro _ ⟨⟨x,y⟩,rfl⟩
      exact ⟨(algebraMap B B' x,algebraMap C C' y), Subtype.ext
        (trace_scalar_boundary R R' B C T B' C' T' l r x y).symm⟩)

def traceScalarHomology (l : ∀ x, algebraMap T T' (algebraMap B T x) = algebraMap B' T' (algebraMap B B' x))
    (r : ∀ y, algebraMap T T' (algebraMap C T y) = algebraMap C' T' (algebraMap C C' y)) :
    (curveCech R B C T).homology →ₛₗ[algebraMap R R'] (curveCech R' B' C' T').homology :=
  (curveCechForms R' B' C' T').symm.toLinearMap.comp
    ((traceScalarClasses R R' B C T B' C' T' l r).comp (curveCechForms R B C T).toLinearMap)

def traceScalarRestrict {A A' : Type*} [AddCommGroup A] [AddCommGroup A']
    [Module R A] [Module R' A'] (f : A →ₛₗ[algebraMap R R'] A') :
    letI : Module R A' := Module.compHom A' (algebraMap R R')
    A →ₗ[R] A' := by
  letI : Module R A' := Module.compHom A' (algebraMap R R')
  exact { toFun := f, map_add' := map_add f, map_smul' := f.map_smulₛₗ }

end
end Q484.Crystal
