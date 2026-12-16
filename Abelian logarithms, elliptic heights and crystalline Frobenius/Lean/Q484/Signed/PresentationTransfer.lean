import Q484.Signed.IntegralCharpoly

namespace Q484.Signed

/-- An intertwining equivalence transports each elementary block in the
rationalized presentation and leaves the integral characteristic element fixed. -/
theorem integralPresentation_transfer {p : ℕ} [Fact p.Prime]
    {D D' : Type*} [AddCommGroup D] [Module ℚ_[p] D]
    [AddCommGroup D'] [Module ℚ_[p] D']
    (E : Module.End ℚ_[p] D) (F : Module.End ℚ_[p] D') (e : D ≃ₗ[ℚ_[p]] D')
    (h : ∀ x, e (E x) = F (e x)) {ξ : PowerSeries ℤ_[p]}
    (data : IntegralPresentation F ξ) : IntegralPresentation E ξ := by
  obtain ⟨ι, fi, de, b, g, μ, hb, hξ⟩ := data
  refine ⟨ι, fi, de, b.map e.symm, g, μ, ?_, hξ⟩
  have hm : LinearMap.toMatrix (b.map e.symm) (b.map e.symm) E =
      LinearMap.toMatrix b b F := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply]
    change b.repr (e (E (e.symm (b j)))) i = b.repr (F (b j)) i
    rw [h, e.apply_symm_apply]
  rw [hm]
  exact hb

end Q484.Signed
