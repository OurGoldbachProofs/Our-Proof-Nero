import Q484.Signed.SigmaRaySum
import Q484.JointCrystal.CurveBoxSlopeCocycle
import Q484.Signed.SigmaGermPoint
import Q484.Signed.SigmaGermOps
import Q484.Signed.SigmaGermOrigin
import Q484.Crystal.Chord

namespace Q484.JointCrystal
open Q484.Signed
open PowerSeries Filter Topology Q484.Crystal WeierstrassCurve.Affine

variable {K : Type*} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K]

private theorem curveBoxSubGerm {x y : LaurentSeries K} {z a b : K}
    (hx : SigmaGermValue x z a) (hy : SigmaGermValue y z b) :
    SigmaGermValue (x-y) z (a-b) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using
    hx.add ((SigmaGermValue.const z (-1)).mul hy)

private theorem curveBoxEvalChord (E : WeierstrassCurve K)
    {x y u v r s : LaurentSeries K} {z X Y U V R S : K} (hz : z ≠ 0)
    (hx : SigmaGermValue x z X) (hy : SigmaGermValue y z Y)
    (hu : SigmaGermValue u z U) (hv : SigmaGermValue v z V)
    (hr : SigmaGermValue r z R) (hs : SigmaGermValue s z S)
    (ch : chordEquations (E.map (algebraMap K (LaurentSeries K))) x y u v r s) :
    chordEquations E X Y U V R S := by
  have dx := curveBoxSubGerm hx hu
  have dy := curveBoxSubGerm hy hv
  have e := (((hr.add (SigmaGermValue.const z E.a₂)).add hx).add hu).mul (dx.mul dx)
  have f := (dy.mul dy).add (((SigmaGermValue.const z E.a₁).mul dy).mul dx)
  have g := (((hs.add hy).add ((SigmaGermValue.const z E.a₁).mul hr)).add
    (SigmaGermValue.const z E.a₃)).mul dx
  have k := dy.mul (curveBoxSubGerm hx hr)
  simp only [chordEquations,WeierstrassCurve.map,pow_two] at ch ⊢
  rw [ch.1] at e
  rw [ch.2] at g
  exact ⟨e.unique f hz,g.unique k hz⟩

private theorem curveBoxChartChord {E : WeierstrassCurve K} {v : PowerSeries K}
    (d : SigmaFormalChart E v) {a b c : K} {P Q R : E.toAffine.Point}
    (hp : d.atPoint a P) (hq : d.atPoint b Q) (hr : d.atPoint c R)
    (ne : P ≠ Q)
    (ch : chordEquations E (affineCoords E.toAffine P false) (affineCoords E.toAffine P true)
        (affineCoords E.toAffine Q false) (affineCoords E.toAffine Q true)
        (affineCoords E.toAffine R false) (affineCoords E.toAffine R true)) :
    P + Q = R := by
  obtain ⟨a₁,b₁,_,_,_,h₁,rfl⟩ := hp
  obtain ⟨a₂,b₂,_,_,_,h₂,rfl⟩ := hq
  obtain ⟨a₃,b₃,_,_,_,h₃,rfl⟩ := hr
  have e : chordEquations E (a₁/b₁) (-1/b₁) (a₂/b₂) (-1/b₂) (a₃/b₃) (-1/b₃) := ch
  refine (chord_add_iff h₁ h₂ h₃ ?_).mpr e
  intro eq
  have t := e.1
  rw [eq,sub_self,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,mul_zero,add_zero] at t
  have ey := sub_eq_zero.mp (eq_zero_of_pow_eq_zero t.symm)
  apply ne
  rw [Point.some.injEq]
  exact ⟨eq,ey⟩

set_option maxHeartbeats 5000000

theorem curveBoxSigmaSum [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart W v) :
    ∀ᶠ z : K in 𝓝[≠] 0, ∀ᶠ q : K in 𝓝[≠] 0,
      d.germPoint (z+q) = d.germPoint z + d.germPoint q ∧
      affineCoords W (d.germPoint z) false ≠ affineCoords W (d.germPoint q) false ∧
      affineCoords W (d.germPoint (z+q)) false =
        curveBoxSlope W (d.germPoint z) (d.germPoint q)^2 -
          affineCoords W (d.germPoint z) false - affineCoords W (d.germPoint q) false := by
  obtain ⟨ox,oy,_,hx,ht,_⟩ := sigmaCanonical_spec h₁ h₃ d
  have germ := sigma_germ_origin p W d
    (sigmaCanonical h₁ h₃ d 0 (traceGenericX W))
    (sigmaCanonical h₁ h₃ d 0 (traceGenericY W)) ox oy hx ht
  have point := d.germPoint_eventually p h₁ h₃
  obtain ⟨s,hs,inj⟩ := d.local_injective p d.germPoint d.germPoint_zero point
  have good : ∀ᶠ a : K in 𝓝 0, ∀ h : a ≠ 0,
      d.atPoint a (d.germPoint a) ∧
      SigmaGermValue (cmRayX h₁ h₃ d (Units.mk0 a h)) 1 (affineCoords W (d.germPoint a) false) ∧
      SigmaGermValue (cmRayY h₁ h₃ d (Units.mk0 a h)) 1 (affineCoords W (d.germPoint a) true) := by
    filter_upwards [point,germ] with a ha ga
    intro h
    obtain ⟨xx,yy⟩ := ga h _ (ha h)
    refine ⟨ha h, SigmaGermValue.scale (Units.mk0 a h) ?_, SigmaGermValue.scale (Units.mk0 a h) ?_⟩
    · simpa only [Units.val_mk0,mul_one] using xx
    · simpa only [Units.val_mk0,mul_one] using yy
  have hg := eventually_eventually_nhds.mpr good
  have nz (a : K) (ha : a ∈ s) (ne : a ≠ 0) : d.germPoint a ≠ 0 :=
    fun e => ne (inj ha (mem_of_mem_nhds hs) (e.trans d.germPoint_zero.symm))
  filter_upwards [good.filter_mono nhdsWithin_le_nhds,hg.filter_mono nhdsWithin_le_nhds,
    nhdsWithin_le_nhds hs,show ∀ᶠ z : K in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin] with z gz near sz nzz
  have add : Tendsto (fun q : K => z+q) (𝓝[≠] 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      (show Tendsto (fun q : K => q) (𝓝[≠] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [good.filter_mono nhdsWithin_le_nhds,add.eventually near,
    nhdsWithin_le_nhds hs,show ∀ᶠ q : K in 𝓝[≠] 0, q ≠ 0 from self_mem_nhdsWithin,
    add.eventually (eventually_ne_nhds nzz),
    (eventually_ne_nhds nzz.symm).filter_mono nhdsWithin_le_nhds] with q gq gs sq nq ns ne
  obtain ⟨pz,xz,yz⟩ := gz nzz
  obtain ⟨pq,xq,yq⟩ := gq nq
  obtain ⟨ps,xs,ys⟩ := gs ns
  have diff : d.germPoint z ≠ d.germPoint q := fun e => ne (inj sz sq e).symm
  have ray := (sigma_ray_add h₁ h₃ d (Units.mk0 z nzz) (Units.mk0 q nq) ne.symm ns).2
  have eq := curveBoxChartChord d pz pq ps diff (curveBoxEvalChord W one_ne_zero xz yz xq yq xs ys ray)
  have nsum : d.germPoint (z+q) ≠ 0 := by
    obtain ⟨_,_,_,_,_,h,e⟩ := ps
    rw [e]
    exact Point.some_ne_zero h
  have op : d.germPoint z ≠ -d.germPoint q := by
    intro e
    apply nsum
    rw [← eq,e,neg_add_cancel]
  obtain ⟨sep,_,ch,_⟩ := curveBoxShortChord W h₁ h₂ h₃ _ _ (nz z sz nzz) (nz q sq nq) diff op
  exact ⟨eq.symm,sep,by rw [← eq]; exact ch⟩

private theorem curveBoxExtendDisk {G : Type*} [AddCommGroup G] (f : K → G)
    (h0 : f 0 = 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ a b : K, ‖a‖ < r → ‖b‖ < r → a ≠ 0 → b ≠ 0 → a ≠ b → a+b ≠ 0 →
      f (a+b) = f a + f b) :
    ∀ z q : K, ‖z‖ < r → ‖q‖ < r → f (z+q) = f z + f q := by
  have close (a b : K) (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a+b‖ < r :=
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
  have avoid (a : K) : ∀ᶠ t : K in 𝓝[≠] 0, t ≠ a := by
    by_cases e : a = 0
    · subst a
      exact self_mem_nhdsWithin
    exact (eventually_ne_nhds (Ne.symm e)).filter_mono nhdsWithin_le_nhds
  have move (a : K) (ha : ‖a‖ < r) :
      ∀ᶠ t : K in 𝓝[≠] 0, f (a+t) = f a + f t := by
    by_cases e : a = 0
    · simp [e,h0]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : K) hr),
      avoid 0,avoid a,avoid (-a)] with t ht nt ne ns
    rw [Metric.mem_ball,dist_zero_right] at ht
    exact h a t ha ht e nt ne.symm (fun eq => ns (by linear_combination eq))
  intro z q hz hq
  by_cases ez : z = 0
  · simp [ez,h0]
  suffices ∀ᶠ _t : K in 𝓝[≠] 0, f (z+q) = f z + f q from this.exists.choose_spec
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : K) hr),move q hq,
    move (z+q) (close _ _ hz hq),avoid (-q),avoid (z-q),avoid (-(z+q))] with t ht eq es nq ne ns
  rw [Metric.mem_ball,dist_zero_right] at ht
  have e := h z (q+t) hz (close _ _ hq ht) ez
    (fun e => nq (by linear_combination e))
    (fun e => ne (by linear_combination -e))
    (fun e => ns (by linear_combination e))
  rw [← add_assoc,es,eq,← add_assoc] at e
  exact add_right_cancel e

theorem curveBoxSigmaDisk [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    {v : PowerSeries K} (d : SigmaFormalChart W v) :
    ∃ r : ℝ, 0 < r ∧ ∀ z q : K, ‖z‖ < r → ‖q‖ < r →
      d.germPoint (z+q) = d.germPoint z + d.germPoint q := by
  obtain ⟨ox,oy,_,hx,ht,_⟩ := sigmaCanonical_spec h₁ h₃ d
  have germ := sigma_germ_origin p W d
    (sigmaCanonical h₁ h₃ d 0 (traceGenericX W))
    (sigmaCanonical h₁ h₃ d 0 (traceGenericY W)) ox oy hx ht
  have point := d.germPoint_eventually p h₁ h₃
  obtain ⟨s,hs,inj⟩ := d.local_injective p d.germPoint d.germPoint_zero point
  have good : ∀ᶠ a : K in 𝓝 0, ∀ h : a ≠ 0,
      d.atPoint a (d.germPoint a) ∧
      SigmaGermValue (cmRayX h₁ h₃ d (Units.mk0 a h)) 1 (affineCoords W (d.germPoint a) false) ∧
      SigmaGermValue (cmRayY h₁ h₃ d (Units.mk0 a h)) 1 (affineCoords W (d.germPoint a) true) := by
    filter_upwards [point,germ] with a ha ga
    intro h
    obtain ⟨xx,yy⟩ := ga h _ (ha h)
    refine ⟨ha h, SigmaGermValue.scale (Units.mk0 a h) ?_, SigmaGermValue.scale (Units.mk0 a h) ?_⟩
    · simpa only [Units.val_mk0,mul_one] using xx
    · simpa only [Units.val_mk0,mul_one] using yy
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (good.and (show ∀ᶠ a in 𝓝 (0 : K), a ∈ s from hs))
  refine ⟨r,hr,curveBoxExtendDisk d.germPoint d.germPoint_zero hr ?_⟩
  intro z q hz hq nz nq ne ns
  have sz := ball (show z ∈ Metric.ball (0 : K) r by rwa [Metric.mem_ball,dist_zero_right])
  have sq := ball (show q ∈ Metric.ball (0 : K) r by rwa [Metric.mem_ball,dist_zero_right])
  have ss := ball (show z+q ∈ Metric.ball (0 : K) r by
    rw [Metric.mem_ball,dist_zero_right]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hz hq))
  obtain ⟨pz,xz,yz⟩ := sz.1 nz
  obtain ⟨pq,xq,yq⟩ := sq.1 nq
  obtain ⟨ps,xs,ys⟩ := ss.1 ns
  have diff : d.germPoint z ≠ d.germPoint q := fun e => ne (inj sz.2 sq.2 e)
  have ray := (sigma_ray_add h₁ h₃ d (Units.mk0 z nz) (Units.mk0 q nq) ne ns).2
  exact (curveBoxChartChord d pz pq ps diff
    (curveBoxEvalChord W one_ne_zero xz yz xq yq xs ys ray)).symm

end Q484.JointCrystal

