import Mathlib
open MeasureTheory Filter Set Topology
namespace SymHolder
variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  {ν : Measure H} [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure] [CompactSpace H] [T2Space H]

theorem fiber {A : Set H} {f : H → ℝ} (ha : MeasurableSet A) (big : 0.99 < ν.real A)
    (hf : Measurable f) (bound : ∃ B : ℝ, ∀ x ∈ A, B ≤ f x)
    (mid : ∀ᵐ x ∂ν, ∀ᵐ h ∂ν, x ∈ A → x-h ∈ A → x+h ∈ A → f (x-h) + f (x+h) ≤ 2 * f x) :
    ∃ b : ℝ, 0.98 ≤ ν.real {x | x ∈ A ∧ f x = b} := by
  let G := {x | x ∈ A ∧ ∀ᵐ h ∂ν, x ∈ A → x-h ∈ A → x+h ∈ A → f (x-h) + f (x+h) ≤ 2 * f x}
  have geq : G =ᵐ[ν] A := by
    filter_upwards [mid] with x hx
    exact ⟨And.left, fun h => ⟨h,hx⟩⟩
  have ne : G.Nonempty := by
    by_contra hg
    have e : ν.real G = ν.real A := congrArg ENNReal.toReal (measure_congr geq)
    rw [Set.not_nonempty_iff_eq_empty.mp hg] at e
    simp at e
    linarith
  obtain ⟨B,hB⟩ := bound
  have low : BddBelow (f '' G) := ⟨B,by rintro _ ⟨x,h,rfl⟩; exact hB _ h.1⟩
  let b := sInf (f '' G)
  have lb : ∀ᵐ x ∂ν, x ∈ A → b ≤ f x := by
    filter_upwards [mid] with x hx
    exact fun h => csInf_le low ⟨x,⟨h,hx⟩,rfl⟩
  let S (n : ℕ) := {x | x ∈ A ∧ b ≤ f x ∧ f x ≤ b + 1 / ((n:ℝ)+1)}
  have ms : ∀ n, MeasurableSet (S n) := fun n =>
    ha.inter ((measurableSet_le measurable_const hf).inter (measurableSet_le hf measurable_const))
  have hs : ∀ n, 0.98 ≤ ν.real (S n) := by
    intro n
    have ep : 0 < 1 / ((n:ℝ)+1) := by positivity
    obtain ⟨_,⟨x,hx,rfl⟩,hfx⟩ := exists_lt_of_csInf_lt (ne.image f)
      (show b < b + 1 / ((n:ℝ)+1) / 2 by linarith)
    have hp : MeasurePreserving (fun h => x + h) ν ν := measurePreserving_add_left ν x
    have hm : MeasurePreserving (fun h => x - h) ν ν := Measure.measurePreserving_sub_left ν x
    have sub : ((fun h => x + h) ⁻¹' S n)ᶜ ≤ᵐ[ν]
        ((fun h => x+h) ⁻¹' A)ᶜ ∪ ((fun h => x-h) ⁻¹' A)ᶜ := by
      filter_upwards [hx.2,hp.quasiMeasurePreserving.ae lb,hm.quasiMeasurePreserving.ae lb] with h hh h1 h2
      intro no
      by_cases a : x+h ∈ A
      · by_cases c : x-h ∈ A
        · have d := hh hx.1 c a
          exact (no ⟨a,h1 a,by have := h2 c; linarith⟩).elim
        · exact Or.inr c
      · exact Or.inl a
    have e := (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae sub)).trans (measureReal_union_le _ _)
    simp only [← measureReal_def] at e
    rw [measureReal_compl (hp.measurable (ms n)), measureReal_compl (hp.measurable ha),
      measureReal_compl (hm.measurable ha)] at e
    simp only [measureReal_def,hp.measure_preimage (ms n).nullMeasurableSet,
      hp.measure_preimage ha.nullMeasurableSet,hm.measure_preimage ha.nullMeasurableSet,
      measure_univ,ENNReal.toReal_one] at e
    simp only [measureReal_def] at big ⊢
    linarith
  have anti : Antitone S := by
    intro n m h x hx
    exact ⟨hx.1,hx.2.1,hx.2.2.trans (add_le_add_right
      (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)) _)⟩
  have eq : (⋂ n, S n) ⊆ {x | x ∈ A ∧ f x = b} := by
    intro x hx
    have e := mem_iInter.mp hx
    refine ⟨(e 0).1,le_antisymm ?_ (e 0).2.1⟩
    have t : Tendsto (fun n : ℕ => b + 1 / ((n:ℝ)+1)) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds (x := b)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ge_of_tendsto t (Eventually.of_forall fun n => (e n).2.2)
  refine ⟨b, le_trans ?_ (measureReal_mono eq)⟩
  have t := tendsto_measure_iInter_atTop (μ := ν) (s := S) (fun n => (ms n).nullMeasurableSet) anti ⟨0,measure_ne_top ν _⟩
  exact ge_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp t) (Eventually.of_forall hs)
#print axioms fiber
end SymHolder
