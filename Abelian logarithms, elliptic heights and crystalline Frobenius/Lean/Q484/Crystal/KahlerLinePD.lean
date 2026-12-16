import Q484.Crystal.KahlerPrimitive
import Q484.Crystal.PDCocycle

namespace Q484.Crystal
open Polynomial KaehlerDifferential
noncomputable section

universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {I : Ideal A} (h : DividedPowers I)

def lineExpansion (x : A) (P : R[X]) := pdExpansion x (P.map (algebraMap R A))

theorem lineExpansion_zero (x : A) (P : R[X]) :
    lineExpansion x P 0 = aeval x P := by
  rw [lineExpansion,pdExpansion_apply,Nat.factorial_zero,Nat.cast_one,mul_one]
  change ((P.map (algebraMap R A)).comp (X + C x)).coeff 0 = _
  rw [coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add,eval_map,aeval_def]

theorem lineExpansion_succ (x : A) (P : R[X]) (n : ℕ) :
    lineExpansion x P (n+1) = lineExpansion x (derivative P) n := by
  unfold lineExpansion
  rw [← pdDiff_apply, ← pdExpansion_derivative, derivative_map]

theorem lineExpansion_D (x : A) (P : R[X]) (n : ℕ) :
    D R A (lineExpansion x P n) = lineExpansion x P (n+1) • D R A x := by
  induction n generalizing P with
  | zero => rw [lineExpansion_succ,lineExpansion_zero,lineExpansion_zero,Derivation.map_aeval]
  | succ n ih => rw [lineExpansion_succ x P n, lineExpansion_succ x P (n+1), ih]

def lineExpansionMap (x : A) : R[X] →ₗ[R] (ℕ →₀ A) where
  toFun := lineExpansion x
  map_add' P Q := by
    ext n
    simp only [lineExpansion,pdExpansion_apply,Polynomial.map_add,map_add,coeff_add,
      add_mul,Finsupp.add_apply]
  map_smul' r P := by
    ext n
    change lineExpansion x (r • P) n = r • lineExpansion x P n
    induction n generalizing P with
    | zero => rw [lineExpansion_zero,lineExpansion_zero,map_smul]
    | succ n ih => rw [lineExpansion_succ,lineExpansion_succ,map_smul,ih]

theorem eval_primitive_sum (δ : A) (f : ℕ →₀ A) (s : Finset ℕ) (hs : f.support ⊆ s) :
    pdEvaluate h δ (pdPrimitive f) = ∑ n ∈ s, f n * h.dpow (n+1) δ := by
  have eq : pdEvaluate h δ (pdPrimitive f) =
      Finsupp.linearCombination A (fun n : ℕ => h.dpow (n+1) δ) f := by
    clear hs
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
    | single n r => rw [pdPrimitive_single]; simp [pdEvaluate]
  rw [eq,Finsupp.linearCombination_apply]
  exact Finsupp.sum_of_support_subset _ hs _ (by simp)

/-- Ordinary relative Kähler differentiation must respect the specified
divided powers along the displacement. This is separate from pdDiff. -/
theorem lineIntegral_D (x δ : A) (hd : δ ∈ I) (P : R[X])
    (compat : ∀ n : ℕ, D R A (h.dpow (n+1) δ) = h.dpow n δ • D R A δ) :
    D R A (pdEvaluate h δ (pdPrimitive (lineExpansion x P))) =
      aeval (x+δ) P • D R A (x+δ) - aeval x P • D R A x := by
  let f := lineExpansion x P
  let s := f.support ∪ (pdDiff f).support
  have hs : f.support ⊆ s := Finset.subset_union_left
  have ht : (pdDiff f).support ⊆ s := Finset.subset_union_right
  have e : pdEvaluate h δ f = aeval (x+δ) P := by
    rw [show f = pdExpansion x (P.map (algebraMap R A)) from rfl,
      pdEvaluate_expansion h hd,eval_map,aeval_def]
  have e₁ : ∑ n ∈ s, f n * h.dpow n δ = aeval (x+δ) P := by
    rw [← e,pdEvaluate,Finsupp.linearCombination_apply]
    exact (Finsupp.sum_of_support_subset _ hs (fun n r => r * h.dpow n δ) (by simp)).symm
  have e₂ : ∑ n ∈ s, f (n+1) * h.dpow (n+1) δ = aeval (x+δ) P - aeval x P := by
    rw [← show pdEvaluate h δ (pdPrimitive (pdDiff f)) =
        ∑ n ∈ s, f (n+1) * h.dpow (n+1) δ from eval_primitive_sum h δ _ s ht,
      pdPrimitive_diff,map_sub,e]
    have ec : f 0 = aeval x P := lineExpansion_zero x P
    rw [ec]
    simp [pdEvaluate,h.dpow_zero hd]
  change D R A (pdEvaluate h δ (pdPrimitive f)) = _
  rw [eval_primitive_sum h δ f s hs,map_sum]
  have hf : ∀ n, D R A (f n) = f (n+1) • D R A x := lineExpansion_D x P
  simp only [Derivation.leibniz,compat,hf,smul_smul,Finset.sum_add_distrib,
    mul_comm (h.dpow _ δ), ← Finset.sum_smul]
  rw [e₁,e₂,map_add]
  module

def linePull (x : A) : Ω[R[X]⁄R] →ₗ[R] Ω[A⁄R] :=
  ((aeval x).toLinearMap.comp ((polynomialEquiv R).toLinearMap.restrictScalars R)).smulRight
    (D R A x)

def lineIntegral (x δ : A) : Ω[R[X]⁄R] →ₗ[R] A :=
  ((pdEvaluate h δ).restrictScalars R).comp
    (((pdPrimitive (A := A)).restrictScalars R).comp
      ((lineExpansionMap x).comp ((polynomialEquiv R).toLinearMap.restrictScalars R)))

def linePrimitiveSystem {J : Type*} (z : J → A) (hz : ∀ i j, z j - z i ∈ I)
    (compat : ∀ i j (n : ℕ), D R A (h.dpow (n+1) (z j - z i)) =
      h.dpow n (z j - z i) • D R A (z j - z i)) :
    PrimitiveSystem R R[X] A J where
  f i := aeval (z i)
  pull i := linePull (z i)
  integral i j := lineIntegral h (z i) (z j - z i)
  pull_D i P := by
    change aeval (z i) (polynomialEquiv R (D R R[X] P)) • D R A (z i) = _
    rw [polynomialEquiv_D,Derivation.map_aeval]
  dI i j w := by
    have he := lineIntegral_D h (z i) (z j - z i) (hz i j) (polynomialEquiv R w) (compat i j)
    rw [show z i + (z j - z i) = z j by abel] at he
    exact he
  Id i j P := by
    change pdEvaluate h (z j - z i) (pdIntegral (z i)
      ((polynomialEquiv R (D R R[X] P)).map (algebraMap R A))) = _
    rw [polynomialEquiv_D,← derivative_map,pd_exact h (hz i j),
      show z i + (z j - z i) = z j by abel,eval_map,eval_map,aeval_def,aeval_def]
  triangle i j k w := pdIntegral_triangle_points h z hz i j k
    ((polynomialEquiv R w).map (algebraMap R A))

end
end Q484.Crystal
