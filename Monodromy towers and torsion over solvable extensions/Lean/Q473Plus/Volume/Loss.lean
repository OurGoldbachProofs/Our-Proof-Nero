import Mathlib

open Filter Topology

namespace Q473Plus.Volume

/-- After dividing by the top power of the pluridegree, all remaining
Hilbert terms have strictly negative degree. The coefficients may depend
on the individual cover. -/
theorem lowerTerms_tendsto_zero {r : ℕ} (coeff : Fin r → ℝ)
    {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => ∑ j : Fin r, coeff j * (m k)⁻¹ ^ (j.val + 1))
      atTop (𝓝 0) := by
  have h : Tendsto (fun k => (m k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hm
  have ht (j : Fin r) :
      Tendsto (fun k => coeff j * (m k)⁻¹ ^ (j.val + 1)) atTop (𝓝 0) := by
    simpa using (h.pow (j.val + 1)).const_mul (coeff j)
  simpa using tendsto_finsetSum Finset.univ (fun j _ => ht j)

variable {ι : Type*} [Fintype ι]

/-- The first limit, on one cover. All section counts are normalized
by the same volume factor and the degree of this cover. -/
theorem loss_on_one_cover {r : ℕ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    {source target : ℕ → ℝ} {base canonical : ℝ}
    (hs : Tendsto source atTop (𝓝 base))
    (ht : Tendsto target atTop (𝓝 canonical))
    (weight ratio : ι → ℝ) (coeff : ι → Fin r → ℝ)
    (hcost : ∀ᶠ k in atTop, source k ≤ target k +
      ∑ v, (weight v * ratio v +
        ∑ j : Fin r, coeff v j * (m k)⁻¹ ^ (j.val + 1))) :
    base ≤ canonical + ∑ v, weight v * ratio v := by
  have hv (v : ι) :
      Tendsto (fun k => weight v * ratio v +
        ∑ j : Fin r, coeff v j * (m k)⁻¹ ^ (j.val + 1))
        atTop (𝓝 (weight v * ratio v)) := by
    simpa using (lowerTerms_tendsto_zero (coeff v) hm).const_add (weight v * ratio v)
  exact le_of_tendsto_of_tendsto hs
    (ht.add (tendsto_finsetSum Finset.univ (fun v _ => hv v))) hcost

/-- The second limit uses only the proportions of marked sheets. -/
theorem eventual_volume_bound {canonical : ℕ → ℝ} {base : ℝ}
    (weight : ι → ℝ) (ratio : ℕ → ι → ℝ)
    (hsparse : ∀ v, Tendsto (fun n => ratio n v) atTop (𝓝 0))
    (hcover : ∀ n, base ≤ canonical n + ∑ v, weight v * ratio n v)
    {c : ℝ} (hc : c < base) :
    ∀ᶠ n in atTop, c < canonical n := by
  have h : Tendsto (fun n => ∑ v, weight v * ratio n v) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ
      (fun v _ => (hsparse v).const_mul (weight v))
  filter_upwards [h.eventually (gt_mem_nhds (sub_pos.mpr hc))] with n hn
  change (∑ v, weight v * ratio n v) < base - c at hn
  linarith [hcover n]

/-- The extended real liminf also allows a sequence unbounded above.
The eventual cost inequality is inside the quantifier over covers. -/
theorem tower_volume_positive {r : ℕ} {m : ℕ → ℝ}
    (hm : Tendsto m atTop atTop)
    {source target : ℕ → ℕ → ℝ} {base : ℝ} {canonical : ℕ → ℝ}
    (hb : 0 < base)
    (hs : ∀ n, Tendsto (source n) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (target n) atTop (𝓝 (canonical n)))
    (weight : ι → ℝ) (ratio : ℕ → ι → ℝ)
    (coeff : ℕ → ι → Fin r → ℝ)
    (hsparse : ∀ v, Tendsto (fun n => ratio n v) atTop (𝓝 0))
    (hcost : ∀ n, ∀ᶠ k in atTop, source n k ≤ target n k +
      ∑ v, (weight v * ratio n v +
        ∑ j : Fin r, coeff n v j * (m k)⁻¹ ^ (j.val + 1))) :
    0 < liminf (fun n => (canonical n : EReal)) atTop := by
  have he := eventual_volume_bound weight ratio hsparse
    (fun n => loss_on_one_cover hm (hs n) (ht n) weight (ratio n) (coeff n)
      (hcost n)) (half_lt_self hb)
  have hp : (0 : EReal) < ((base / 2 : ℝ) : EReal) := by
    exact_mod_cast half_pos hb
  refine lt_of_lt_of_le hp ?_
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [he] with n hn
  exact EReal.coe_le_coe_iff.mpr hn.le

end Q473Plus.Volume
