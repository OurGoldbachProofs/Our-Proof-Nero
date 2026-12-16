
import Q484.Signed.LocalAdditive

open Filter Topology
namespace Q484.AddGauss

set_option maxHeartbeats 1500000

variable (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
  [CompleteSpace L] [CharZero L] [NormedAlgebra ℚ_[p] L] {n : ℕ}

include p
theorem unique_aux {G : Type} [AddCommGroup G] [TopologicalSpace G]
    (c : G → Fin n → L) (r : (Fin n → L) → G)
    (hr : ∀ᶠ x in 𝓝 0, r (c x) = x)
    (e : (Fin n → L) → G) (he : ContinuousAt e 0) (he0 : e 0 = 0)
    (headd : ∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2)
    (heder : HasFDerivAt (c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0)
    (han : AnalyticAt L (c ∘ e) 0)
    (i : Fin n) (a : L → G) (ha : ContinuousAt a 0) (ha0 : a 0 = 0)
    (haadd : ∀ᶠ z in 𝓝 (0 : L × L), a (z.1 + z.2) = a z.1 + a z.2)
    (hader : HasDerivAt (c ∘ a) (Pi.single i 1) 0) :
    ∀ᶠ z in 𝓝 0, a z = e (Pi.single i z) := by
  let I := ContinuousLinearEquiv.refl L (Fin n → L)
  have h : HasStrictFDerivAt (c ∘ e) (I : (Fin n → L) →L[L] (Fin n → L)) 0 := by
    have hd := han.hasStrictFDerivAt
    rw [hd.hasFDerivAt.unique heder] at hd
    exact hd
  let s := h.localInverse (c ∘ e) I 0
  let b := s ∘ (c ∘ a)
  have h0 : (c ∘ a) 0 = (c ∘ e) 0 := by simp [ha0, he0]
  have hs : HasFDerivAt s (ContinuousLinearMap.id L (Fin n → L)) ((c ∘ a) 0) := by
    rw [h0]
    exact h.to_localInverse.hasFDerivAt
  have hb : HasDerivAt b (Pi.single i 1) 0 := hs.comp_hasDerivAt 0 hader
  have hb0 : b 0 = 0 := by
    change s ((c ∘ a) 0) = 0
    rw [h0]
    exact h.localInverse_apply_image
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb0] using hb.continuousAt.tendsto
  have ta : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [ha0] using ha.tendsto
  have te : Tendsto e (𝓝 0) (𝓝 0) := by simpa only [he0] using he.tendsto
  have tc : Tendsto (c ∘ a) (𝓝 0) (𝓝 ((c ∘ e) 0)) := by
    rw [← h0]
    exact hader.continuousAt.tendsto
  have hab : ∀ᶠ z in 𝓝 0, a z = e (b z) := by
    filter_upwards [ta.eventually hr, (te.comp tb).eventually hr,
      tc.eventually h.eventually_right_inverse] with z hz hz' hcz
    change c (e (b z)) = c (a z) at hcz
    exact hz.symm.trans ((congrArg r hcz.symm).trans hz')
  have t1 : Tendsto (@Prod.fst L L) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have t2 : Tendsto (@Prod.snd L L) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  have t3 : Tendsto (fun z : L × L => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add] using t1.add t2
  have t4 := (tb.comp t1).prodMk_nhds (tb.comp t2)
  have t5 : Tendsto (fun z : L × L => b z.1 + b z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using (tb.comp t1).add (tb.comp t2)
  have hadd : ∀ᶠ z in 𝓝 (0 : L × L), b (z.1 + z.2) = b z.1 + b z.2 := by
    filter_upwards [haadd, t1.eventually hab, t2.eventually hab,
      t4.eventually headd, t5.eventually h.eventually_left_inverse] with z hz hx hy heq hleft
    change a z.1 = e (b z.1) at hx
    change a z.2 = e (b z.2) at hy
    change e (b z.1 + b z.2) = e (b z.1) + e (b z.2) at heq
    change s (c (a (z.1 + z.2))) = _
    rw [hz, hx, hy, ← heq]
    exact hleft
  have each (j : Fin n) : ∀ᶠ z in 𝓝 0, b z j = (Pi.single i z : Fin n → L) j := by
    have hj : HasDerivAt (fun z => b z j) ((Pi.single i 1 : Fin n → L) j) 0 :=
      hasDerivAt_pi.mp hb j
    have hja : ∀ᶠ z in 𝓝 (0 : L × L), b (z.1 + z.2) j = b z.1 j + b z.2 j := by
      filter_upwards [hadd] with z hz
      rw [hz, Pi.add_apply]
    filter_upwards [Q484.Signed.local_additive_linear p hj hja] with z hz
    simpa [Pi.single_apply, ite_mul] using hz
  filter_upwards [hab, eventually_all.mpr each] with z hz hall
  exact hz.trans (congrArg e (funext hall))

end Q484.AddGauss
