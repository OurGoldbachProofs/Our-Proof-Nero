import Q484.AddChange.LetterSum
import Q484.Local.CoefficientHeight

namespace Q484.Local

theorem jointEnvelope.merge {K : Type*} [Field K] [NumberField K]
    {F G : K → Prop} {H J : ℝ}
    (hF : jointEnvelope F H) (hG : jointEnvelope G J) :
    jointEnvelope (fun z => F z ∨ G z) (H + J) := by
  obtain ⟨f,a,hf,ha,hfin,harch,hcost⟩ := hF
  obtain ⟨g,b,hg,hb,gfin,garch,gcost⟩ := hG
  refine ⟨fun v => f v + g v, fun v => a v + b v,
    fun v => add_nonneg (hf v) (hg v), fun v => add_nonneg (ha v) (hb v),
    ?_, ?_, ?_⟩
  · rintro v z (hz | hz)
    · exact (hfin v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hg v)))
    · exact (gfin v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (hf v)))
  · rintro v z (hz | hz)
    · exact (harch v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hb v)))
    · exact (garch v z hz).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (ha v)))
  · intro s
    rw [coefficientCost_add]
    exact add_le_add (hcost s) (gcost s)

end Q484.Local
