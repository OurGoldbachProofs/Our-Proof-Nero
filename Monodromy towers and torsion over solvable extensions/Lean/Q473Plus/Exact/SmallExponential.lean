import Q473Plus.Exact.LogLimit

namespace Q473Plus.Exact
open NormedSpace Filter Topology Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A]

theorem smallExponential (hr : 0 < (expSeries ℚ_[p] A).radius)
    (P : Set A) (hc : IsCompact P) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ P,
      ((p : ℚ_[p])^n • x) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius ∧
      matrixLog hr (exp ((p : ℚ_[p])^n • x)) = (p : ℚ_[p])^n • x := by
  let f := fun t : ℚ_[p] × P => t.1 • t.2.val
  have cf : Continuous f := continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  have h : ∀ᶠ x in 𝓝 (0 : A),
      x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius ∧ matrixLog hr (exp x) = x :=
    (show ∀ᶠ x in 𝓝 (0 : A), x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius from Metric.eball_mem_nhds _ hr).and (matrixLog_exp hr)
  obtain ⟨U,sub,op,h0⟩ := mem_nhds_iff.mp h
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hc
  have cl : IsClosed (Prod.fst '' (f ⁻¹' Uᶜ)) :=
    isClosedMap_fst_of_compactSpace _ (op.isClosed_compl.preimage cf)
  have ho : (0 : ℚ_[p]) ∈ (Prod.fst '' (f ⁻¹' Uᶜ))ᶜ := by
    rintro ⟨⟨a,x⟩,hx,ha⟩
    change a = 0 at ha
    subst a
    exact hx (by simpa only [f,zero_smul] using h0)
  have ht : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
  filter_upwards [ht.eventually (cl.isOpen_compl.mem_nhds ho)] with n hn
  intro x hx
  apply sub
  by_contra hnot
  exact hn ⟨⟨_,⟨x,hx⟩⟩,hnot,rfl⟩

end Q473Plus.Exact
