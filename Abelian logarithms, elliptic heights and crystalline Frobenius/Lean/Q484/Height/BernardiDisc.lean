import Q484.Signed.SigmaEllipticValues

namespace Q484.Height
open PowerSeries Filter Topology Q484.Signed

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

noncomputable def bernardiSum (P : PowerSeries K) (z : K) : K :=
  ∑' n : ℕ, coeff n (bernardiSeries P) * z^n

/-- Both required series converge on the same disk. The ordinate is
read directly in the completed-square chart, with no change of x. -/
theorem bernardi_disc_values (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {P : PowerSeries K} (d : SigmaFormalChart E P)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 →
      bernardiSum P z ≠ 0 ∧ SeriesValue z (bernardiSeries P) (bernardiSum P z) ∧
      ∀ A, d.atPoint z A → SeriesValue z (1 + X^2*P) (z^2*sigmaPointX A) := by
  obtain ⟨ev,A,B,_,hb,h⟩ := d.bounds p h1 h3
  have small : ∀ᶠ z : K in 𝓝 0, ‖z‖ * B < 1 :=
    (show Continuous (fun z : K => ‖z‖ * B) by fun_prop).continuousAt
      |>.eventually (gt_mem_nhds (by simp))
  filter_upwards [bernardi_local p ev h,small] with z hz hsmall
  intro hn
  obtain ⟨s,hs,hs'⟩ := hz hn
  have es : bernardiSum P z = s := hs.1.tsum_eq
  rw [es]
  refine ⟨fun e => ?_,hs,?_⟩
  · simp [e] at hs'
  · rintro Q ⟨a,b,ha,hb',nb,he,rfl⟩
    have hv : SeriesValue z P (∑' n : ℕ, coeff n P * z^n) :=
      ⟨sigma_hasSum hb.le (a := fun i => coeff i P) h hsmall,
        sigma_absolute hb.le (a := fun i => coeff i P) h hsmall⟩
    have ho : SeriesValue z 1 1 := by simpa using SeriesValue.X_pow z 0
    have hw := ho.add ((SeriesValue.X_pow z 2).mul hv)
    have eq := (hw.mul hb').unique_of_eq ((SeriesValue.X_pow z 2).mul ha) d.coordinate
    have e : 1 + z^2*(∑' n : ℕ, coeff n P * z^n) = z^2*(a/b) := by
      rw [← mul_div_assoc]
      exact (eq_div_iff nb).mpr eq
    rw [e] at hw
    exact hw

end Q484.Height
