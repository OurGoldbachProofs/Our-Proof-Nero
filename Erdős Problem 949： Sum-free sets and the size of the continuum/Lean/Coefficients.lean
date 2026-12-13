import Geometry

namespace E949
open Finset

variable {ι : Type} {U : Set (ι → ℚ)} [Fintype U]
    {p x y : ι → ℚ} {a b : ℚ}

theorem Mix.coefficients (h : Mix p U x a) :
    ∃ w : U → ℚ, (∀ u, 0 ≤ w u) ∧ (∑ u, w u) = 1 - a ∧
      ∀ i, x i = a * p i + ∑ u, w u * u.val i := by
  classical
  induction h with
  | point =>
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> simp
  | @offset v hv =>
    let u : U := ⟨v,hv⟩
    refine ⟨fun z => if z = u then 1 else 0, ?_, ?_, ?_⟩
    · intro z
      by_cases h : z = u <;> simp [h]
    · simp
    · intro i
      simp [ite_mul, u]
  | @pair v t a b _ _ ih ik =>
    obtain ⟨w,hw,ws,wv⟩ := ih
    obtain ⟨r,hr,rs,rt⟩ := ik
    refine ⟨fun u => (w u + r u) / 2, ?_, ?_, ?_⟩
    · intro u
      exact div_nonneg (add_nonneg (hw u) (hr u)) (by norm_num)
    · rw [← Finset.sum_div, Finset.sum_add_distrib, ws, rs]
      ring
    · intro i
      have split : (∑ u : U, (w u + r u) / 2 * u.val i) =
          ((∑ u : U, w u * u.val i) + ∑ u : U, r u * u.val i) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl (fun u _ => by ring)
      simp only [mid,wv i,rt i,split]
      ring

/-- The two expansions of the oriented test point from R001, Lemma 1. -/
theorem difference_coefficients (hx : Mix p U x a) (hy : Mix p U y b) :
    ∃ γ : U → ℚ, (∑ u, γ u) = -(a-b) ∧
      (∀ i, (x-y) i = (a-b)*p i + ∑ u, γ u * u.val i) ∧
      (∀ i, (x-y) i = 2*(a-b)*p i + ∑ u, γ u * (p+u.val) i) := by
  obtain ⟨w,_,ws,wv⟩ := hx.coefficients
  obtain ⟨r,_,rs,rt⟩ := hy.coefficients
  have total : (∑ u, (w u - r u)) = -(a-b) := by
    rw [Finset.sum_sub_distrib,ws,rs]
    ring
  have first : ∀ i, (x-y) i = (a-b)*p i + ∑ u : U, (w u-r u)*u.val i := by
    intro i
    simp only [Pi.sub_apply,wv i,rt i,sub_mul,Finset.sum_sub_distrib]
    ring
  refine ⟨fun u => w u - r u,total,first,?_⟩
  intro i
  rw [first i]
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,total]
  ring

#print axioms difference_coefficients
end E949

