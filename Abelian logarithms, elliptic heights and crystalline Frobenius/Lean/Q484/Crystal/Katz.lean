import Mathlib

namespace Q484.Crystal

variable {K : Type*} [Field K]

-- In the ordered basis (ω, ξ), use the vector (x,1).
def KatzEigen (M : Matrix (Fin 2) (Fin 2) K) (a x : K) : Prop :=
  M 0 0 * x + M 0 1 = a * x ∧ M 1 0 * x + M 1 1 = a

theorem katz_reconstruct {M : Matrix (Fin 2) (Fin 2) K} {a b x y : K}
    (ha : KatzEigen M a x) (hb : KatzEigen M b y) (h : a ≠ b) :
    x ≠ y ∧ M 1 0 ≠ 0 ∧ x = (a - M 1 1) / M 1 0 ∧
    y = (b - M 1 1) / M 1 0 ∧
    M 0 0 = (a*x - b*y)/(x-y) ∧ M 0 1 = (b-a)*x*y/(x-y) ∧
    M 1 0 = (a-b)/(x-y) ∧ M 1 1 = (b*x-a*y)/(x-y) := by
  obtain ⟨u,v⟩ := ha
  obtain ⟨w,z⟩ := hb
  have d : x ≠ y := by
    intro e
    subst y
    exact h (v.symm.trans z)
  have c : M 1 0 ≠ 0 := by
    intro e
    rw [e, zero_mul, zero_add] at v z
    exact h (v.symm.trans z)
  refine ⟨d,c,(eq_div_iff c).2 ?_,(eq_div_iff c).2 ?_,
    (eq_div_iff (sub_ne_zero.mpr d)).2 ?_, (eq_div_iff (sub_ne_zero.mpr d)).2 ?_,
    (eq_div_iff (sub_ne_zero.mpr d)).2 ?_, (eq_div_iff (sub_ne_zero.mpr d)).2 ?_⟩
  · linear_combination v
  · linear_combination z
  · linear_combination u - w
  · linear_combination x * w - y * u
  · linear_combination v - z
  · linear_combination x * z - y * v

-- Mohajer (7.1), with the E₂ normalization.
theorem katz_transcendental [CharZero K] {x value : K}
    (hx : Transcendental ℚ x) (hv : 12*x = value) :
    Transcendental ℚ value := by
  intro h
  apply hx
  have e : x = value / (12 : K) := by
    rw [eq_div_iff (by norm_num : (12 : K) ≠ 0), mul_comm, hv]
  rw [e]
  have t : IsAlgebraic ℚ (12 : K)⁻¹ := by
    have t0 : IsAlgebraic ℚ (algebraMap ℚ K (12 : ℚ)⁻¹) := isAlgebraic_algebraMap _
    simpa using t0
  rw [div_eq_mul_inv]
  exact IsAlgebraic.mul h t

-- Restricted to the ordinary zero locus. SB 8.3 gives non-CM;
-- Mohajer (7.5) supplies a model and the vanishing in this basis.
theorem katz_zero_transcendental [CharZero K] {j : K}
    (h0 : j ≠ 0) (h1728 : j ≠ 1728) (nonCM : Prop)
    (sb : j ≠ 0 → j ≠ 1728 → nonCM)
    (model : IsAlgebraic ℚ j → nonCM → ∃ x : K, Transcendental ℚ x ∧ 12*x = 0) :
    Transcendental ℚ j := by
  intro hj
  obtain ⟨x,hx,hv⟩ := model hj (sb h0 h1728)
  exact katz_transcendental hx hv (isAlgebraic_zero)

-- SB 8.10 and the distinct CM fields of the exceptional pair.
theorem katz_zero_separation [CharZero K] {j k : K} (hne : j ≠ k) (isog : Prop)
    (sb : isog → IsAlgebraic ℚ j ∧ IsAlgebraic ℚ k)
    (hj : j ≠ 0 → j ≠ 1728 → Transcendental ℚ j)
    (hk : k ≠ 0 → k ≠ 1728 → Transcendental ℚ k)
    (cm : (j = 0 ∧ k = 1728) ∨ (j = 1728 ∧ k = 0) → ¬ isog) : ¬ isog := by
  intro hi
  obtain ⟨a,b⟩ := sb hi
  refine cm ?_ hi
  by_cases e : j = 0
  · exact Or.inl ⟨e, Classical.byContradiction fun f => hk (fun g => hne (e.trans g.symm)) f b⟩
  · have f : j = 1728 := Classical.byContradiction fun g => hj e g a
    exact Or.inr ⟨f, Classical.byContradiction fun g => hk g (fun t => hne (f.trans t.symm)) b⟩

end Q484.Crystal


