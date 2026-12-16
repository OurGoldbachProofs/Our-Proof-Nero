import Q484.Rank.ComplexPadic

namespace Q484.Curve
open Polynomial Q484.Rank

private theorem approxRadius (r m : ℝ) (hr : 0 < r) (hm : 0 < m)
    (n : ℕ) (hn : 0 < n) :
    ((n + 1 : ℝ) * ((r / m) ^ n / (n + 1))) ^ (n : ℝ)⁻¹ * m = r := by
  have ht : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ ht,← Real.rpow_natCast,← Real.rpow_mul (div_pos hr hm).le,
    mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0),Real.rpow_one,div_mul_cancel₀ _ hm.ne']

theorem complexPadicDense (F : Type*) [Field F] [CharZero F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [Algebra F ℂ_[p]] :
    DenseRange (algebraMap F ℂ_[p]) := by
  let S := Set.range (algebraMap F ℂ_[p])
  have sub : {z : ℂ_[p] | IsAlgebraic ℚ_[p] z} ⊆ closure S := by
    intro z hz
    change IsAlgebraic ℚ_[p] z at hz
    let f := minpoly ℚ_[p] z
    have hm : f.Monic := minpoly.monic hz.isIntegral
    have hn : 0 < f.natDegree := minpoly.natDegree_pos hz.isIntegral
    rw [Metric.mem_closure_iff]
    intro r hr
    have hε : 0 < (r / max ‖z‖ 1) ^ f.natDegree / (f.natDegree + 1) := by positivity
    have hd : DenseRange (algebraMap ℚ ℚ_[p]) := Padic.denseRange_ratCast p
    obtain ⟨g,hg,he,hc⟩ :=
      exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hd hm hε
    have hdeg : (g.map (algebraMap ℚ ℚ_[p])).natDegree = f.natDegree :=
      (g.natDegree_map _).trans he.symm
    obtain ⟨b,hb,hdist⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε
      (show f.aeval z = 0 from minpoly.aeval _ _) hm (hg.map _) hdeg hc (IsAlgClosed.splits _)
    rw [approxRadius r _ hr (by positivity) _ hn] at hdist
    refine ⟨b,?_,by rwa [dist_eq_norm]⟩
    let i := algebraMap F ℂ_[p]
    have eq : (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℚ ℚ_[p]) =
        i.comp (algebraMap ℚ F) := Subsingleton.elim _ _
    rw [aroots_def,Polynomial.map_map,eq,← Polynomial.map_map,
      Splits.roots_map (IsAlgClosed.splits _),Multiset.mem_map] at hb
    obtain ⟨w,_,hw⟩ := hb
    exact ⟨w,hw⟩
  intro x
  exact closure_minimal sub isClosed_closure (complexPadic_dense p x)

end Q484.Curve
