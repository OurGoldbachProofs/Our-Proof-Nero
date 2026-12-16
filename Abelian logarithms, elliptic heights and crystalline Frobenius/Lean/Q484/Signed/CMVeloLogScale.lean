import Q484.Signed.SigmaInverse
import Q484.Signed.SigmaEllipticValues
import Q484.Signed.BernardiUniformMultiple

namespace Q484.Signed
open Q484.Height Filter Topology PowerSeries WeierstrassCurve.Affine

private theorem cm_near_multiple {G M : Type*} [AddCommGroup G] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] (loc : G →+ M) {S : G → Prop}
    (near : ∀ᶠ A in comap loc (𝓝 0), S A) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ A : G, S (m • A) := by
  obtain ⟨U,hu,good⟩ := bernardi_neighborhood loc near
  let _ : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple (A := fun _ : Unit => G) (fun _ => U.comap loc)
  refine ⟨n,hn,?_⟩
  rintro m ⟨k,rfl⟩ A
  apply good
  rw [mul_smul]
  exact mem () (k • A)

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] {E E' : WeierstrassCurve K} {v w : PowerSeries K}

private def cm_velo_parameter : E.toAffine.Point → K
  | .zero => 0
  | .some x y _ => -x / y

private theorem cm_velo_parameter_eq {d : SigmaFormalChart E v} {z : K}
    {A : E.toAffine.Point} (h : d.atPoint z A) :
    cm_velo_parameter (E := E) A = d.parameter z := by
  obtain ⟨a,b,ha,_,hb,_,rfl⟩ := h
  rw [SigmaFormalChart.parameter,ha.1.tsum_eq]
  change -(a/b) / (-1/b) = a
  field_simp

variable {G G' M M' : Type*} [AddCommGroup G] [AddCommGroup G'] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [CompactSpace M]
    [T2Space M] [TotallyDisconnectedSpace M] [AddCommGroup M']
    [TopologicalSpace M'] [IsTopologicalAddGroup M'] [CompactSpace M']
    [T2Space M'] [TotallyDisconnectedSpace M']

set_option maxHeartbeats 900000 in
theorem cm_velo_log_scale (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (d : SigmaFormalChart E v) (d' : SigmaFormalChart E' w)
    (loc : G →+ M) (loc' : G' →+ M') (u : G →+ K) (u' : G' →+ K)
    (i : G →+ E.toAffine.Point) (j : G' →+ E'.toAffine.Point)
    (f : E.toAffine.Point →+ E'.toAffine.Point) (f₀ : G →+ G')
    (comm : ∀ P, f (i P) = j (f₀ P)) (l : K)
    (hu : Tendsto u (comap loc (𝓝 0)) (𝓝 0))
    (hu' : Tendsto u' (comap loc' (𝓝 0)) (𝓝 0))
    (chart : ∀ᶠ P in comap loc (𝓝 0), P ≠ 0 → u P ≠ 0 ∧ d.atPoint (u P) (i P))
    (chart' : ∀ᶠ Q in comap loc' (𝓝 0), Q ≠ 0 → u' Q ≠ 0 ∧ d'.atPoint (u' Q) (j Q))
    (scale : ∀ᶠ z in 𝓝 (0 : K), z ≠ 0 → ∀ A, d.atPoint z A → d'.atPoint (l*z) (f A))
    (P : G) : u' (f₀ P) = l * u P := by
  obtain ⟨_,_,hz,_,_,_,_,_,r,hr,hinj⟩ := d'.inverse p
  have small : Tendsto (fun A => l * u A) (comap loc (𝓝 0)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := l)).mul hu
  have source : ∀ᶠ A in comap loc (𝓝 0), l * u A ∈ Metric.ball (0 : K) r ∧
      cm_velo_parameter (E := E') (j (f₀ A)) = d'.parameter (l * u A) := by
    filter_upwards [chart,hu.eventually scale,small (Metric.ball_mem_nhds _ hr)] with A hc hs hA
    refine ⟨hA,?_⟩
    by_cases h : A = 0
    · rw [h,map_zero,map_zero,map_zero,mul_zero,hz]
      rfl
    rw [← comm]
    exact cm_velo_parameter_eq (hs (hc h).1 _ (hc h).2)
  have target : ∀ᶠ B in comap loc' (𝓝 0), u' B ∈ Metric.ball (0 : K) r ∧
      cm_velo_parameter (E := E') (j B) = d'.parameter (u' B) := by
    filter_upwards [chart',hu' (Metric.ball_mem_nhds _ hr)] with B hc hB
    refine ⟨hB,?_⟩
    by_cases h : B = 0
    · rw [h,map_zero,map_zero,hz]
      rfl
    exact cm_velo_parameter_eq (hc h).2
  obtain ⟨a,ha,sa⟩ := cm_near_multiple loc source
  obtain ⟨b,hb,tb⟩ := cm_near_multiple loc' target
  have hs := sa (a*b) (dvd_mul_right _ _) P
  have ht := tb (a*b) (dvd_mul_left _ _) (f₀ P)
  rw [map_nsmul f₀] at hs
  have he := hinj ht.1 hs.1 (ht.2.symm.trans hs.2)
  rw [map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,mul_left_comm l] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.mul_pos ha hb).ne') he

end Q484.Signed
