import Q484.Signed.PresentationTransfer
import Q484.Signed.IntegralProduct

namespace Q484.Signed

/-- Adjoining one distinguished factor multiplies the specified integral
representative by that polynomial. -/
theorem integralPresentation_cons {p : ℕ} [Fact p.Prime] {U V : Type*}
    [AddCommGroup U] [Module ℚ_[p] U] [AddCommGroup V] [Module ℚ_[p] V]
    (f : Polynomial ℤ_[p]) (hf : f.Monic)
    (E : Module.End ℚ_[p] U) (R : Module.End ℚ_[p] V)
    (e : U ≃ₗ[ℚ_[p]] AdjoinRoot (f.map (algebraMap ℤ_[p] ℚ_[p])) × V)
    (he : ∀ x, e (E x) =
      (AdjoinRoot.root (f.map (algebraMap ℤ_[p] ℚ_[p])) * (e x).1, R (e x).2))
    {ξ : PowerSeries ℤ_[p]} (tail : IntegralPresentation R ξ) :
    IntegralPresentation E ((f : PowerSeries ℤ_[p]) * ξ) := by
  obtain ⟨ι, fi, de, c, g, μ, hR, hξ⟩ := tail
  obtain ⟨κ, fk, dk, b, hb⟩ := integralBlocks_adjoinRoot f hf c R hR
  apply integralPresentation_transfer E
    ((Algebra.lmul ℚ_[p] _ (AdjoinRoot.root (f.map (algebraMap ℤ_[p] ℚ_[p])))).prodMap R)
    e he
  refine ⟨κ, fk, dk, b, f * g, μ, hb, ?_⟩
  have heq : PowerSeries.C (p : ℤ_[p]) ^ μ * ((f * g : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) =
      (f : PowerSeries ℤ_[p]) * (PowerSeries.C (p : ℤ_[p]) ^ μ * (g : PowerSeries ℤ_[p])) := by
    simp [mul_left_comm]
  rw [heq]
  obtain ⟨u, hu⟩ := hξ
  exact ⟨u, by rw [mul_assoc, hu]⟩

end Q484.Signed
