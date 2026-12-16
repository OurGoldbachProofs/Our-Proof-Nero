import Mathlib

namespace Q484.Quant
open MvPolynomial

private theorem exponentBound {ι R : Type*} [CommSemiring R]
    {f : MvPolynomial ι R} {r : ℕ} (hd : f.totalDegree ≤ r)
    {m : ι →₀ ℕ} (hm : m ∈ f.support) (i : ι) : m i ≤ r :=
  (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree f i).trans hd)

theorem supportCardBound {ι R : Type*} [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) {r : ℕ} (hd : f.totalDegree ≤ r) :
    f.support.card ≤ (r + 1) ^ Fintype.card ι := by
  classical
  let encode : f.support → ι → Fin (r + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le (exponentBound hd m.property i)⟩
  have inj : Function.Injective encode := by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa using Fintype.card_le_of_injective encode inj

/-- The bounded-height exceptions in the quantitative theorem form a finite set. -/
theorem finiteBoundedPolynomials (ι : Type*) [Fintype ι] (r : ℕ) (H : ℝ) :
    {f : MvPolynomial ι ℤ | f.totalDegree ≤ r ∧ ∀ m, |(f.coeff m : ℝ)| ≤ H}.Finite := by
  classical
  let M := {m : ι →₀ ℕ // ∀ i, m i ≤ r}
  let encode : M → ι → Fin (r + 1) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le (m.property i)⟩
  haveI : Finite M := Finite.of_injective encode (by
    intro a b h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i)))
  let S := {f : MvPolynomial ι ℤ | f.totalDegree ≤ r ∧ ∀ m, |(f.coeff m : ℝ)| ≤ H}
  let values : S → M → ↥(Set.Icc (-⌈H⌉) ⌈H⌉) := fun f m =>
    ⟨f.val.coeff m.val, by
      have h : |(f.val.coeff m.val : ℝ)| ≤ (⌈H⌉ : ℤ) :=
        (f.property.2 m.val).trans (Int.le_ceil H)
      apply Set.mem_Icc.mpr
      exact_mod_cast abs_le.mp h⟩
  change S.Finite
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective values
  intro f g heq
  apply Subtype.ext
  apply MvPolynomial.ext
  intro m
  by_cases hm : ∀ i, m i ≤ r
  · exact congrArg Subtype.val (congrFun heq ⟨m, hm⟩)
  · have hz (p : S) : p.val.coeff m = 0 := by
      by_contra h
      exact hm (exponentBound p.property.1 (mem_support_iff.mpr h))
    exact (hz f).trans (hz g).symm

end Q484.Quant
