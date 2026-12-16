import Q484.Signed.Units

namespace Q484.Signed

theorem converse_orbit {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℤ) (ha : (p : ℤ) ∣ a)
    {W Δ : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Fintype Δ]
    (orb : Δ → W) (x : W)
    (generate : Submodule.span ℤ_[p] (insert x (Set.range orb)) = ⊤)
    (trace_c : ∑ g, orb g = ((a : ℤ_[p]) - 2) • x) :
    Submodule.span ℤ_[p] (Set.range orb) = ⊤ := by
  let U := Submodule.span ℤ_[p] (Set.range orb)
  have hs : ∑ g, orb g ∈ U := U.sum_mem fun g _ => Submodule.subset_span ⟨g,rfl⟩
  rw [trace_c] at hs
  have hu : IsUnit ((a : ℤ_[p]) - 2) := by
    simpa only [neg_sub] using (signedUnits hp a ha).2.1.neg
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at hs
  have hx : x ∈ U := by
    have h := U.smul_mem (↑u⁻¹ : ℤ_[p]) hs
    rwa [← mul_smul,Units.inv_mul,one_smul] at h
  apply top_unique
  rw [← generate]
  apply Submodule.span_le.mpr
  rintro y (rfl | hy)
  · exact hx
  · exact Submodule.subset_span hy

end Q484.Signed
