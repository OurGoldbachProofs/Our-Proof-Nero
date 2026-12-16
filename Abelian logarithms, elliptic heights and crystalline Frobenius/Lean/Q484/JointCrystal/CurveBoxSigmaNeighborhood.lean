import Q484.JointCrystal.CurveBoxSigmaTranslate

namespace Q484.JointCrystal.CurveBoxShort
open PowerSeries Q484.HeightGrid Q484.Signed Q484.Crystal Filter Topology

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve K} [ell : W.IsElliptic] {v : PowerSeries K}
    (d : SigmaFormalChart W v) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (hX : D.X₀*d.w = X^2*d.t)

include hX in
theorem sigmaCoordinate : D.X₀ = 1 + X^2*v := by
  have hn : d.w ≠ 0 := by
    intro hz
    have ht0 := d.coordinate
    rw [hz,mul_zero] at ht0
    have hz' := (mul_eq_zero.mp ht0.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have h := d.tangent
    simp [hz,hz'] at h
  exact mul_right_cancel₀ hn (hX.trans d.coordinate.symm)

theorem puncturedShift {P : K → Prop} (h : ∀ᶠ w in 𝓝[≠] (0 : K), P w) :
    ∀ᶠ z in 𝓝[≠] (0 : K), ∀ᶠ q in 𝓝[≠] (0 : K), P (z+q) := by
  have h₀ : ∀ᶠ w in 𝓝 (0 : K), w ≠ 0 → P w := eventually_nhdsWithin_iff.mp h
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h₀
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : K) hε),
    show ∀ᶠ z in 𝓝[≠] (0 : K), z ≠ 0 from self_mem_nhdsWithin] with z hz hne
  have lim : Tendsto (fun q : K => z + q) (𝓝[≠] 0) (𝓝 z) := by
    have hid : Tendsto (fun q : K => q) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hid.const_add z
  have ha : ∀ᶠ w in 𝓝 z, w ∈ Metric.ball (0 : K) ε := Metric.isOpen_ball.mem_nhds hz
  have hb : ∀ᶠ w in 𝓝 z, w ≠ 0 :=
    isOpen_compl_singleton.mem_nhds (show z ∈ ({0} : Set K)ᶜ from hne)
  filter_upwards [lim.eventually ha,lim.eventually hb] with q hq hn
  exact he hq hn

include alg ell h₁ h₃ hX in
theorem sigmaNeighborhood (B : PowerSeries K) (a : K)
    (hc : sigmaCurv B = -(v+C a)*B^2)
    {A R : ℝ} (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ A*R^n) (hR : 0 ≤ R) :
    ∀ᶠ z in 𝓝[≠] (0 : K), ∀ᶠ q in 𝓝[≠] (0 : K), hValue (sigmaCurv (X*B)) (z+q) =
      -(affineCoords W.toAffine (d.germPoint (z+q)) false + a)*(hValue (X*B) (z+q))^2 :=
  puncturedShift (D.sigmaTranslateConst p d h₁ h₃ (D.sigmaCoordinate d hX) B a hc hσ hR)

end Q484.JointCrystal.CurveBoxShort

