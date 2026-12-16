import Q484.AddChange.Weighted

open NumberField Q484.Local

namespace Q484.AddChange

variable {L : Type*} [Field L] [NumberField L]

theorem letterSum (a : InfinitePlace L → ℝ) {H : ℝ}
    (ha : coefficientCost ∅ (fun _ => 0) a ≤ H) (C d : ℝ) (hd : 0 ≤ d) :
    coefficientCost ∅ (fun _ => 0) (fun v => C + d * a v) ≤ C + d * H := by
  refine le_trans ?_ (add_le_add (le_refl C) (mul_le_mul_of_nonneg_left ha hd))
  simpa using weighted ∅ (fun _ => 0) a 1 1 (by decide) (by decide) d C hd

end Q484.AddChange

namespace Q484.Local

theorem jointEnvelope.mono {L : Type*} [Field L] [NumberField L]
    {family smaller : L → Prop} {H H' : ℝ} (h : jointEnvelope family H)
    (hsub : ∀ x, smaller x → family x) (hle : H ≤ H') : jointEnvelope smaller H' := by
  obtain ⟨f, a, hf, ha, hfin, hinf, hc⟩ := h
  exact ⟨f, a, hf, ha, fun v x hx => hfin v x (hsub x hx),
    fun v x hx => hinf v x (hsub x hx), fun s => (hc s).trans hle⟩

end Q484.Local
