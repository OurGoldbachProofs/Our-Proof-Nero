import Q484.Geometry.InverseCoordinates

namespace Q484.Curve
open Q484.Geometry Filter Topology
variable {L : Type*} [NontriviallyNormedField L] [CompleteSpace L]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000 in
theorem multiImplicit {V : Type*} [NormedAddCommGroup V] [NormedSpace L V] [CompleteSpace V] (f : V × L → L) (b : L) (hf : AnalyticAt L f (0,b))
    (h0 : f (0,b) = 0) (hd : deriv (fun y => f (0,y)) b ≠ 0) :
    ∃ g : V → L, AnalyticAt L g 0 ∧ g 0 = b ∧ ∀ᶠ z in 𝓝 0, f (z,g z) = 0 := by
  let D := fderiv L f (0,b)
  let i := ContinuousLinearMap.inr L V L
  let j := ContinuousLinearMap.inl L V L
  let d := D (i 1)
  have df : HasFDerivAt f D (i b) := hf.differentiableAt.hasFDerivAt
  have dn : d ≠ 0 := by
    have he : deriv (fun y => f (0,y)) b = d := (df.comp b i.hasFDerivAt).hasDerivAt.deriv
    rw [← he]
    exact hd
  let r := fun z : V × L => f (z + (0,b)) - D z
  have hr : AnalyticAt L r 0 :=
    (hf.comp_of_eq (analyticAt_id.add (analyticAt_const (v := ((0,b) : V × L)))) (zero_add _)).sub
      (D.analyticAt 0)
  have dr : HasFDerivAt r (0 : (V × L) →L[L] L) 0 := by
    have d0 : HasFDerivAt f D ((0 : V × L) + (0,b)) := by rw [zero_add]; exact df
    have hh : HasFDerivAt (fun z : V × L => f (z + (0,b))) D 0 := by
      exact d0.comp 0 ((hasFDerivAt_id (𝕜 := L) (0 : V × L)).add_const (0,b))
    have h := hh.sub D.hasFDerivAt
    simp only [sub_self] at h
    exact h
  let J := d⁻¹ • i
  let G := fun z : V × L => z + J (r z)
  have ha : AnalyticAt L G 0 := analyticAt_id.add ((J.analyticAt _).comp hr)
  have hz : G 0 = 0 := by simp [G,r,h0]
  have dg : HasFDerivAt G (ContinuousLinearMap.id L (V × L)) 0 := by
    have hh : HasFDerivAt (fun z => J (r z)) (0 : (V × L) →L[L] (V × L)) 0 := by
      have h := J.hasFDerivAt.comp (0 : V × L) dr
      simp at h
      exact h
    have h := (hasFDerivAt_id (𝕜 := L) (0 : V × L)).add hh
    simp only [add_zero] at h
    exact h
  have ds : HasStrictFDerivAt G (ContinuousLinearMap.id L (V × L)) 0 := by
    rw [← dg.fderiv]
    exact ha.hasStrictFDerivAt
  obtain ⟨s,_,s0,inv,_,an⟩ := inverse_coordinates hz ds
  let t := j - J.comp (D.comp j)
  have hs : AnalyticAt L (fun z => s (t z)) 0 :=
    (an ha).comp_of_eq (t.analyticAt 0) (map_zero t)
  refine ⟨fun z => (s (t z)).2 + b,
    ((ContinuousLinearMap.snd L V L).analyticAt _ |>.comp hs).add analyticAt_const, ?_, ?_⟩
  · simp [s0]
  have ht : Tendsto t (𝓝 0) (𝓝 0) := by simpa using (t.continuous.tendsto 0)
  filter_upwards [ht.eventually inv] with z h
  generalize hw : s (t z) = w at h ⊢
  obtain ⟨x,y⟩ := w
  have h1 := congrArg Prod.fst h
  change x + d⁻¹ • (0 : V) = z - d⁻¹ • (0 : V) at h1
  simp only [smul_zero,add_zero,sub_zero] at h1
  subst x
  have h2 := congrArg Prod.snd h
  change y + d⁻¹ * (f (z+0,y+b) - D (z,y)) = 0 - d⁻¹ * D (z,0) at h2
  have de : D (z,y) = D (z,0) + y * d := by
    rw [show (z,y) = (z,(0:L)) + y • i 1 by ext <;> simp [i],map_add,map_smul]
    rfl
  rw [add_zero,de] at h2
  have hh := congrArg (fun a => d * a) h2
  simp only [mul_add,mul_sub,mul_zero,← mul_assoc,mul_inv_cancel₀ dn,one_mul] at hh
  change f (z,y+b) = 0
  linear_combination hh




end Q484.Curve

