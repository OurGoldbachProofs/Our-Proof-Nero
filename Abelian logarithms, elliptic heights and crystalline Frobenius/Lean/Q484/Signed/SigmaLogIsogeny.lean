import Q484.Signed.SigmaLogGlobal

namespace Q484.Signed
open Filter Topology PowerSeries

theorem sigma_log_isogeny (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    [IsUltrametricDist K] [CompleteSpace K] {E E' : WeierstrassCurve K} {v v' : PowerSeries K}
    {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M]
    (loc : G →+ M) (P : G → E.toAffine.Point) (f : E.toAffine.Point → E'.toAffine.Point)
    (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' v') (u w : G →+ K) (l : K)
    (hu : Tendsto u (comap loc (𝓝 0)) (𝓝 0))
    (src : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → u A ≠ 0 ∧ d.atPoint (u A) (P A))
    (tgt : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → d'.atPoint (w A) (f (P A)))
    (image : ∀ᶠ z in 𝓝 0, z ≠ 0 → ∀ Q, d.atPoint z Q → d'.atPoint (l * z) (f Q)) :
    ∀ A, w A = l * u A := by
  have h : w = l • u := by
    apply sigma_log_global p loc (fun A => f (P A)) d'
    filter_upwards [src,tgt,hu.eventually image] with A hs ht hi hn
    exact ⟨ht hn,hi (hs hn).1 _ (hs hn).2⟩
  intro A
  rw [h]
  rfl

end Q484.Signed
