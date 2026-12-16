import Q484.Crystal.CechLocal
import Q484.Crystal.CechQuasi
import Q484.Crystal.KahlerLocal

namespace Q484.Crystal
noncomputable section
open KaehlerDifferential

universe u
variable (R : Type*) [CommRing R] (B C T : Type u)
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

def kahlerTotalD : (B × C) →ₗ[R] ((Ω[B⁄R] × Ω[C⁄R]) × T) :=
  ((D R B).toLinearMap.prodMap (D R C).toLinearMap).prod
    (((IsScalarTower.toAlgHom R B T).toLinearMap.comp (LinearMap.fst R B C)) -
     ((IsScalarTower.toAlgHom R C T).toLinearMap.comp (LinearMap.snd R B C)))

def kahlerTotalNext : ((Ω[B⁄R] × Ω[C⁄R]) × T) →ₗ[R] Ω[T⁄R] where
  toFun p := KaehlerDifferential.map R R B T p.1.1 -
    KaehlerDifferential.map R R C T p.1.2 - D R T p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by
    change (KaehlerDifferential.map R R B T).restrictScalars R (r • p.1.1) -
      (KaehlerDifferential.map R R C T).restrictScalars R (r • p.1.2) -
      (D R T).toLinearMap (r • p.2) = r • ((KaehlerDifferential.map R R B T).restrictScalars R p.1.1 -
      (KaehlerDifferential.map R R C T).restrictScalars R p.1.2 - (D R T).toLinearMap p.2)
    rw [map_smul, map_smul, map_smul, smul_sub, smul_sub]

theorem kahlerTotalSquare (p : B × C) :
    kahlerTotalNext R B C T (kahlerTotalD R B C T p) = 0 := by
  change KaehlerDifferential.map R R B T (D R B p.1) -
    KaehlerDifferential.map R R C T (D R C p.2) -
    D R T (algebraMap B T p.1 - algebraMap C T p.2) = 0
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, map_sub, sub_self]

variable {A : Type u} [CommRing A] [Algebra R A]
  [Algebra A B] [Algebra A C] [Algebra A T]
  [IsScalarTower R A B] [IsScalarTower R A C] [IsScalarTower R A T]
  [IsScalarTower A B T] [IsScalarTower A C T]

/-- Affine comparison for the two-term truncation of relative de Rham. -/
def kahlerTotalH1Equiv (a b : A) (hab : IsCoprime a b)
    [IsLocalization.Away a B] [IsLocalization.Away b C]
    [IsLocalization.Away (a*b) T] [IsLocalization.Away (algebraMap A C a) T] :
    (LinearMap.ker (0 : Ω[A⁄R] →ₗ[R] Ω[T⁄R]) ⧸
      cechBoundaries (D R A).toLinearMap 0 (fun _ => rfl)) ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) := by
  let u := (IsScalarTower.toAlgHom R A B).toLinearMap.prod
    (IsScalarTower.toAlgHom R A C).toLinearMap
  let v := (((KaehlerDifferential.map R R A B).restrictScalars R).prod
    ((KaehlerDifferential.map R R A C).restrictScalars R)).prod (0 : Ω[A⁄R] →ₗ[R] T)
  let l := IsScalarTower.toAlgHom A B T
  let r := IsScalarTower.toAlgHom A C T
  have sq : ((KaehlerDifferential.map R R B T).restrictScalars A).comp
      (KaehlerDifferential.map R R A B) =
      ((KaehlerDifferential.map R R C T).restrictScalars A).comp
      (KaehlerDifferential.map R R A C) := by
    ext t
    change KaehlerDifferential.map R R B T (KaehlerDifferential.map R R A B (D R A t)) =
      KaehlerDifferential.map R R C T (KaehlerDifferential.map R R A C (D R A t))
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply]
  refine cechH1LocalEquiv (D R A).toLinearMap (0 : Ω[A⁄R] →ₗ[R] Ω[T⁄R])
    (kahlerTotalD R B C T) (kahlerTotalNext R B C T) (fun _ => rfl)
    (kahlerTotalSquare R B C T) u v 0 ?_ ?_ ?_ ?_
  · intro x
    change ((KaehlerDifferential.map R R A B (D R A x),
      KaehlerDifferential.map R R A C (D R A x)), (0 : T)) =
      ((D R B (algebraMap A B x), D R C (algebraMap A C x)),
        algebraMap B T (algebraMap A B x) - algebraMap C T (algebraMap A C x))
    simp only [KaehlerDifferential.map_D, ← IsScalarTower.algebraMap_apply, sub_self]
  · intro w
    change (0 : Ω[T⁄R]) = KaehlerDifferential.map R R B T
      (KaehlerDifferential.map R R A B w) - KaehlerDifferential.map R R C T
      (KaehlerDifferential.map R R A C w) - D R T 0
    rw [map_zero, sub_zero]
    exact (sub_eq_zero.mpr (LinearMap.congr_fun sq w)).symm
  · rintro ⟨⟨x,y⟩,z⟩ hz
    obtain ⟨s,t,hst⟩ := cech_surjective a b hab l r z
    change algebraMap B T s - algebraMap C T t = z at hst
    change KaehlerDifferential.map R R B T x - KaehlerDifferential.map R R C T y -
      D R T z = 0 at hz
    rw [← hst, map_sub] at hz
    obtain ⟨w,⟨hx,hy⟩,_⟩ := kahler_local_cech R a b hab (x - D R B s) (y - D R C t)
      (D' := T) (by
        rw [map_sub, map_sub, KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact sub_eq_zero.mp (by convert hz using 1; abel))
    refine ⟨w, -(s,t), rfl, ?_⟩
    rw [map_neg]
    change ((KaehlerDifferential.map R R A B w - x,
      KaehlerDifferential.map R R A C w - y), (0 : T) - z) =
      ((-(D R B s), -(D R C t)), -(algebraMap B T s - algebraMap C T t))
    rw [hx, hy, hst, zero_sub, sub_right_comm x, sub_right_comm y, sub_self, sub_self,
      zero_sub, zero_sub]
  · rintro w ⟨s,t⟩ _ he
    change ((KaehlerDifferential.map R R A B w, KaehlerDifferential.map R R A C w),
      (0 : T)) = ((D R B s, D R C t), algebraMap B T s - algebraMap C T t) at he
    have hx := congrArg (fun p : (Ω[B⁄R] × Ω[C⁄R]) × T => p.1.1) he
    have hy := congrArg (fun p : (Ω[B⁄R] × Ω[C⁄R]) × T => p.1.2) he
    have hz : (0 : T) = algebraMap B T s - algebraMap C T t := congrArg Prod.snd he
    obtain ⟨x,⟨hs,ht⟩,_⟩ := cech_glue a b hab l r s t (sub_eq_zero.mp hz.symm)
    refine ⟨x, ?_⟩
    apply (kahler_local_cech R a b hab (D' := T) (D R B s) (D R C t)
      (by rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, sub_eq_zero.mp hz.symm])).unique
    · change KaehlerDifferential.map R R A B (D R A x) = _ ∧
        KaehlerDifferential.map R R A C (D R A x) = _
      rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, hs, ht]
      exact ⟨rfl,rfl⟩
    · exact ⟨hx,hy⟩

end
end Q484.Crystal
