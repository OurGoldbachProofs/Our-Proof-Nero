import Q484.Projection.ProjectiveChartTransition
import Q484.Projection.Degree

open MvPolynomial
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
variable {ι : Type} (K : Type) [Field K] (i j : ι)
set_option maxHeartbeats 900000

def swapVar (hij : i ≠ j) (k : {k : ι // k ≠ j}) : {k : ι // k ≠ i} :=
  if h : k.val = i then ⟨j, hij.symm⟩ else ⟨k.val, h⟩

theorem swapVar_swapVar (hij : i ≠ j) (k : {k : ι // k ≠ j}) :
    swapVar j i hij.symm (swapVar i j hij k) = k := by
  apply Subtype.ext
  by_cases h : k.val = i
  · simp [swapVar, h]
  · simp [swapVar, h, k.property]

def swapEquiv (hij : i ≠ j) : {k : ι // k ≠ j} ≃ {k : ι // k ≠ i} where
  toFun := swapVar i j hij
  invFun := swapVar j i hij.symm
  left_inv := swapVar_swapVar i j hij
  right_inv := swapVar_swapVar j i hij.symm

theorem changeChart_X [DecidableEq {k : ι // k ≠ i}] (hij : i ≠ j)
    (k : {k : ι // k ≠ j}) :
    changeChart K i j (X k) = chartVar K ⟨j, hij.symm⟩ (swapEquiv i j hij k) := by
  change _ = chartVar K ⟨j, hij.symm⟩ (swapVar i j hij k)
  rw [changeChart, eval₂Hom_X', chartVar]
  by_cases h : k.val = i
  · simp [swapVar, h, evalFrac, specialize, hij.symm, toFrac]
  · have hn : swapVar i j hij k ≠ ⟨j, hij.symm⟩ := by
      intro he
      apply k.property
      simpa [swapVar, h] using congrArg Subtype.val he
    rw [ite_eq_right hn]
    simp [swapVar, h, evalFrac, specialize, hij.symm, toFrac]

theorem changeChart_rename [DecidableEq {k : ι // k ≠ i}] (hij : i ≠ j) (p : poly K j) :
    changeChart K i j p = aeval (chartVar K (⟨j, hij.symm⟩ : {k : ι // k ≠ i}))
      (rename (swapEquiv i j hij) p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, aeval_C, IsScalarTower.algebraMap_apply K (poly K i) (frac K i) a,
      changeChart, eval₂Hom_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, map_mul, map_mul, hp, rename_X, aeval_X, changeChart_X K i j hij]

end
end Q484.Projection.ProjectiveChart
