import Q484.Crystal.PDCoordinate

namespace Q484.Crystal
noncomputable section
namespace ChartSquare
variable {R A B C D U V : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  (Y : ChartSquare R A B C D) (b : U ≃ₗ[R] B) (f : V ≃ₗ[R] D)

def reindexForms : ChartSquare R A U C V where
  d := b.symm.toLinearMap.comp Y.d
  e := f.symm.toLinearMap.comp Y.e
  r := Y.r
  s := f.symm.toLinearMap.comp (Y.s.comp b.toLinearMap)
  comm x := by
    change f.symm (Y.s (b (b.symm (Y.d x)))) = f.symm (Y.e (Y.r x))
    rw [LinearEquiv.apply_symm_apply,Y.comm]

def reindexComparison : Comparison (Y.reindexForms b f) Y where
  a := LinearMap.id
  b := b.toLinearMap
  c := LinearMap.id
  f := f.toLinearMap
  dcomm x := b.apply_symm_apply _
  ecomm z := f.apply_symm_apply _
  rcomm x := rfl
  scomm y := f.apply_symm_apply _
  liftB y := ⟨b.symm y,0,by change b (b.symm y) - y = Y.d 0; rw [LinearEquiv.apply_symm_apply,sub_self,map_zero]⟩
  detectB t x h := ⟨x,(congrArg b.symm h.symm).trans (b.symm_apply_apply _)⟩
  liftA x h := ⟨x,by change b.symm (Y.d x) = 0; rw [h,map_zero],rfl⟩
  detectD t x h := ⟨x,(congrArg f.symm h.symm).trans (f.symm_apply_apply _)⟩
  liftC x h := ⟨x,by change f.symm (Y.e x) = 0; rw [h,map_zero],rfl⟩
  detectC _ _ h := h

end ChartSquare

universe u
variable {R : Type*} [CommRing R] {B C T : Type u}
  [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]
  (P : PDCoordinate R B) (Q : PDCoordinate R C) (S : PDCoordinate R T)

def pdChartSquare : ChartSquare R (B × C) (pdNormalized P.deriv × pdNormalized Q.deriv)
    T (pdNormalized S.deriv) :=
  (kahlerChartSquare R B C T).reindexForms (LinearEquiv.prodCongr P.forms Q.forms) S.forms

def pdChartComparison : ChartSquare.Comparison (pdChartSquare P Q S)
    (kahlerChartSquare R B C T) := by
  unfold pdChartSquare
  apply ChartSquare.reindexComparison

def pdChartEquiv : (pdChartSquare P Q S).H1 ≃ₗ[R]
    (LinearMap.ker (kahlerTotalNext R B C T) ⧸
      cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)) :=
  (ChartSquare.compare (pdChartComparison P Q S)).trans (kahlerChartH1 R B C T)

end
end Q484.Crystal


