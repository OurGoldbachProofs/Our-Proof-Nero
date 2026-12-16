import Q473Plus.Lie.PowerFixed

namespace Q473Plus.Lie
open Matrix
variable {p d n : ℕ} [Fact p.Prime]
variable {K : Type*} [CommRing K]

theorem primitive_lift_ne_zero (j : ℤ_[p] →+* K) (hj : Function.Injective j)
    {v v' : Fin d → ℤ_[p]} (hn : 1 ≤ n)
    (hv : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (hc : ∀ i, (p : ℤ_[p])^n ∣ v i - v' i) : j ∘ v' ≠ 0 := by
  obtain ⟨i,hi⟩ := hv
  intro he
  have hz : v' i = 0 := hj ((show j (v' i) = 0 from congrFun he i).trans (map_zero j).symm)
  have hd := (pow_dvd_pow (p : ℤ_[p]) hn).trans (hc i)
  exact hi (by simpa only [pow_one,hz,sub_zero] using hd)

theorem map_mulVec_eq_zero (j : ℤ_[p] →+* K) (M : Mat d p) (v : Fin d → ℤ_[p])
    (h : M *ᵥ v = 0) : M.map j *ᵥ (j ∘ v) = 0 := by
  funext i
  have he := congrArg j (congrFun h i)
  simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
    Function.comp_apply,Pi.zero_apply,map_zero] using he

theorem mat_sub_eq_pow_smul {M M' : Mat d p}
    (hc : ∀ i k, (p : ℤ_[p])^n ∣ M i k - M' i k) :
    ∃ Z : Mat d p, M - M' = (p : ℤ_[p])^n • Z := by
  choose z hz using hc
  refine ⟨Matrix.of z,?_⟩
  apply Matrix.ext
  intro i k
  exact hz i k

end Q473Plus.Lie
