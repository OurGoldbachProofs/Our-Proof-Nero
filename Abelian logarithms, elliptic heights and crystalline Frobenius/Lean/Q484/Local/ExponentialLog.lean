import Q484.Local.ParameterCurve
import Q484.Geometry.CurveLog

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local

set_option maxHeartbeats 600000 in
theorem exponentialLog (p : ℕ) [hp : Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (hc : ‖(p : K)‖ < 1) (integral : ∀ n : ℕ, ‖(n : K)‖ ≤ 1)
    (t : schemePoints A (fieldSource K) → ρ → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (hzero : C.evalK e C.he = 0) :
    ∃ (r : ℝ) (c : K → schemePoints A (fieldSource K)), 0 < r ∧ c 0 = 0 ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r → c (x+y) = c x + c y) ∧
      ∀ z : K, ‖z‖ < r → ParameterLimit (K := K) p t (c z)
        (z • fun j => Lie.eval A e v (C.germ j)) := by
  obtain ⟨r, a, hr, ha, add, deriv⟩ := parameterCurve p C he v ultra
  let c : K → schemePoints A (fieldSource K) := fun z => Additive.ofMul (a z).val
  have hadd : ∀ x y : K, ‖x‖ < r → ‖y‖ < r → c (x+y) = c x + c y :=
    fun x y hx hy => congrArg Additive.ofMul (add x y hx hy)
  have ht' : t ∘ c = fun z => C.evalK (a z).1 (a z).2 :=
    funext fun z => ht _ (a z).2
  have hz : t (c 0) = 0 := by
    exact (congrArg (fun q : {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U} =>
      t (Additive.ofMul q.val)) ha).trans ((ht e C.he).trans hzero)
  have hd : HasDerivAt (t ∘ c) (fun j => Lie.eval A e v (C.germ j)) 0 := by
    rw [ht']
    exact hasDerivAt_pi.mpr fun j => deriv (C.coord j)
  refine ⟨r, c, hr, ?_, hadd, parameterLimit_on_curve p hp.out.pos hc integral
    t c _ hz hd r hr hadd⟩
  exact congrArg Additive.ofMul ((congrArg Subtype.val ha).trans he)

end Q484.Local
