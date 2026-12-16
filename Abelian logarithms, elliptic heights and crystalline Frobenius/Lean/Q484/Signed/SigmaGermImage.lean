import Q484.Signed.SigmaGermPoint
import Q484.Signed.SigmaGermRational
import Q484.Signed.SigmaCanonical
import Q484.Signed.SigmaRationalPull

namespace Q484.Signed
open PowerSeries Filter Topology WeierstrassCurve.Affine Q484.Crystal

set_option maxHeartbeats 2400000 in
theorem sigma_germ_image
    {K : Type*} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Infinite E.toAffine.Point]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Fintype f.ker] [DecidablePred (· ∈ f.ker)]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ) 
    (source target : PowerSeries K)
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (hsource : SigmaFormalChart E source) (htarget : SigmaFormalChart E' target)
    (A : TraceAtlas E.toAffine) (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hx : sigmaCanonical h1 h3 hsource 0 x =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericX E'.toAffine)))
    (hy : sigmaCanonical h1 h3 hsource 0 y =
      sigmaLaurentScale l (sigmaCanonical h1' h3' htarget 0 (traceGenericY E'.toAffine)))
    (gs : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      SigmaGermValue (sigmaCanonical h1 h3 hsource 0 (traceGenericX E.toAffine)) z
        (affineCoords E.toAffine P false) ∧
      SigmaGermValue (sigmaCanonical h1 h3 hsource 0 (traceGenericY E.toAffine)) z
        (affineCoords E.toAffine P true))
    (gt : ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, htarget.atPoint z P →
      SigmaGermValue (sigmaCanonical h1' h3' htarget 0 (traceGenericX E'.toAffine)) z
        (affineCoords E'.toAffine P false) ∧
      SigmaGermValue (sigmaCanonical h1' h3' htarget 0 (traceGenericY E'.toAffine)) z
        (affineCoords E'.toAffine P true)) :
    ∀ᶠ z : K in 𝓝 0, z ≠ 0 → ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P) := by
  have hs := hsource.germPoint_cofinite p h1 h3
  have hm : Tendsto (fun z : K => (l : K) * z) (𝓝 0) (𝓝 0) := by
    have hmul : Continuous (fun z : K => (l : K)*z) := continuous_const.mul continuous_id
    simpa only [mul_zero] using hmul.tendsto 0
  have hm' : Tendsto (fun z : K => (l : K) * z) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z : K in 𝓝[≠] 0, (l : K)*z ≠ 0 from
        (show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).mono fun _ hn => mul_ne_zero l.ne_zero hn)⟩
  have ht := (htarget.germPoint_cofinite p h1' h3').comp hm'
  have hn : ∀ᶠ Q : E'.toAffine.Point in cofinite, Q ≠ 0 := eventually_cofinite.mpr (by simp)
  have h := hs.eventually ((trace_atlas_eval A).and (ev.and
    ((sigma_germ_rational A (sigmaCanonical h1 h3 hsource 0) x).and
      ((sigma_germ_rational A (sigmaCanonical h1 h3 hsource 0) y).and
        ((trace_kernel_cofinite f).eventually hn)))))
  have punctured : ∀ᶠ z : K in 𝓝[≠] 0, ∀ P, hsource.atPoint z P →
      htarget.atPoint ((l : K) * z) (f P) := by
    have hz0 : ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hz0, h, ht.eventually hn, gs.filter_mono nhdsWithin_le_nhds,
      (hm.eventually gt).filter_mono nhdsWithin_le_nhds,
      (hsource.germPoint_eventually p h1 h3).filter_mono nhdsWithin_le_nhds,
      (hm.eventually (htarget.germPoint_eventually p h1' h3')).filter_mono nhdsWithin_le_nhds]
        with z hz hh hq a b c d
    intro P hp
    have hz' := mul_ne_zero l.ne_zero (show z ≠ 0 from hz)
    have ep := SigmaFormalChart.atPoint_unique hp (c hz)
    subst P
    obtain ⟨⟨ax,ay⟩,⟨ex,ey⟩,rx,ry,hf⟩ := hh
    obtain ⟨ux,uy⟩ := a hz _ (c hz)
    rw [← ax] at ux
    rw [← ay] at uy
    obtain ⟨vx,vy⟩ := b hz' _ (d hz')
    have sx := SigmaGermValue.scale l vx
    have sy := SigmaGermValue.scale l vy
    rw [← hx] at sx
    rw [← hy] at sy
    have eq := sigma_affineCoords_ext hq hf ((rx z _ hz ux uy sx).trans ex)
      ((ry z _ hz ux uy sy).trans ey)
    rw [← eq]
    exact d hz'

  exact eventually_nhdsWithin_iff.mp punctured

end Q484.Signed
