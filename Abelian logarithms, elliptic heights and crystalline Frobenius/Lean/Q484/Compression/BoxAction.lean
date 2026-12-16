import Q484.Compression.ExponentBox
import Q484.Compression.FullCoeff
import Q484.Compression.PolynomialMatrix
import Q484.Compression.MultiplyDegree

noncomputable section
namespace Q484.Compression
open MvPolynomial
variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m K : ℕ)

theorem overflow_mem (d : σ →₀ ℕ) (x : σ) (hx : x ∈ full) (hd : m ≤ d x) :
    monomial d (1 : ℂ) ∈ fullPowerIdeal (↑full) m := by
  have hle : Finsupp.single x m ≤ d := by
    intro i
    by_cases hi : x = i
    · subst i
      simpa using hd
    · simp [Finsupp.single_apply, hi]
  have h : (X x : MvPolynomial σ ℂ)^m ∈ fullPowerIdeal (↑full) m :=
    Ideal.subset_span ⟨x, hx, rfl⟩
  have hh := (fullPowerIdeal (↑full) m).mul_mem_left
    (monomial (d - Finsupp.single x m) (1 : ℂ)) h
  rw [X_pow_eq_monomial, monomial_mul_monomial, tsub_add_cancel_of_le hle, one_mul] at hh
  exact hh

def boxMatrix (T : Module.End ℂ (MvPolynomial σ ℂ)) :=
  polyMatrix (ExponentBox.inclusion full m K) T

theorem box_mul_left (p : MvPolynomial σ ℂ) (S : Module.End ℂ (MvPolynomial σ ℂ)) :
    boxMatrix full m K (polyMul p) * boxMatrix full m K S =
      boxMatrix full m K ((polyMul p).comp S) := by
  apply polyMatrix_mul_of_zero _ _ _ (ExponentBox.inclusion full m K).injective
  intro j d _ hd i
  by_cases h : d.degree < K
  · have hbad : ¬ ∀ x ∈ full, d x < m :=
      fun hgood => hd ⟨⟨d,hgood,h⟩,rfl⟩
    push Not at hbad
    obtain ⟨x,hx,hxm⟩ := hbad
    exact polyMul_coeff_of_lt_coord p d i.val ⟨x, (i.full_lt x hx).trans_le hxm⟩
  · exact polyMul_coeff_of_lt_degree p d i.val (i.degree_lt.trans_le (le_of_not_gt h))

def subEnd (A : Matrix σ σ ℂ) : Module.End ℂ (MvPolynomial σ ℂ) :=
  (aeval (linearFormSub A)).toLinearMap

set_option maxHeartbeats 1000000 in
theorem box_sub_left (A : Matrix σ σ ℂ)
    (fixing : ∀ x ∈ full, linearFormSub A x = X x)
    (S : Module.End ℂ (MvPolynomial σ ℂ)) :
    boxMatrix full m K (subEnd A) * boxMatrix full m K S =
      boxMatrix full m K ((subEnd A).comp S) := by
  apply polyMatrix_mul_of_zero _ _ _ (ExponentBox.inclusion full m K).injective
  intro j d _ hd i
  change (aeval (linearFormSub A) (monomial d (1 : ℂ))).coeff i.val = 0
  by_cases h : d.degree < K
  · have hbad : ¬ ∀ x ∈ full, d x < m :=
      fun hgood => hd ⟨⟨d,hgood,h⟩,rfl⟩
    push Not at hbad
    obtain ⟨x,hx,hxm⟩ := hbad
    exact fullPowerIdeal_coeff_zero (full := ↑full) (m := m) (e := i.val)
      (p := aeval (linearFormSub A) (monomial d (1 : ℂ))) i.full_lt
      (linearSubIdeal A (↑full) m fixing _ (overflow_mem full m d x hx hxm))
  · exact (substitution_homogeneous A d).coeff_eq_zero
      (ne_of_lt (i.degree_lt.trans_le (le_of_not_gt h)))

theorem box_conjugate (A : Matrix σ σ ℂ)
    (fixing : ∀ x ∈ full, linearFormSub A x = X x) (p : MvPolynomial σ ℂ) :
    boxMatrix full m K (subEnd A) * boxMatrix full m K (polyMul p) =
      boxMatrix full m K (polyMul (aeval (linearFormSub A) p)) *
        boxMatrix full m K (subEnd A) := by
  rw [box_sub_left full m K A fixing, box_mul_left]
  apply congrArg (boxMatrix full m K)
  apply LinearMap.ext
  intro q
  exact map_mul (aeval (linearFormSub A)) p q

end Q484.Compression
