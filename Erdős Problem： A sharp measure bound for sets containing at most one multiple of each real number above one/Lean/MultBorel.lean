import MultDefs
open Set MeasureTheory Filter
open scoped ENNReal symmDiff
namespace Multiples

def LebesgueSharp (D : Set ℝ) (c : ℝ) : Prop :=
  IsGreatest {v : ℝ≥0∞ | ∃ S : Set ℝ, NullMeasurableSet S volume ∧ S ⊆ D ∧ Admissible S ∧ volume S = v}
    (ENNReal.ofReal c)

private theorem admissible_subset {T S : Set ℝ} (h : T ⊆ S) (ha : Admissible S) :
    Admissible T :=
  fun x hx m n hm hn a b => ha x hx m n hm hn (h a) (h b)

theorem Sharp.lebesgue {D c} (h : Sharp D c) : LebesgueSharp D c := by
  constructor
  · obtain ⟨S,hs,sub,ha,e⟩ := h.1
    exact ⟨S,hs.nullMeasurableSet,sub,ha,e⟩
  · rintro v ⟨S,hs,sub,ha,e⟩
    obtain ⟨T,ts,ht,eq⟩ := hs.exists_measurable_subset_ae_eq
    exact h.2 ⟨T,ht,ts.trans sub,admissible_subset ts ha,(measure_congr eq).trans e⟩

theorem stability_lift {D V : Set ℝ} {c : ℝ}
    (h : ∀ S : Set ℝ, MeasurableSet S → S ⊆ D → Admissible S →
      volume.real (S ∆ V) ≤ 4200 * (c - volume.real S)) :
    ∀ S : Set ℝ, NullMeasurableSet S volume → S ⊆ D → Admissible S →
      volume.real (S ∆ V) ≤ 4200 * (c - volume.real S) := by
  intro S hs sub ha
  obtain ⟨T,ts,ht,eq⟩ := hs.exists_measurable_subset_ae_eq
  have eq' : T ∆ V =ᵐ[volume] S ∆ V := by
    filter_upwards [eq] with x hx
    simp only [Set.mem_symmDiff,hx]
  rw [← measureReal_congr eq', ← measureReal_congr eq]
  exact h T ht (ts.trans sub) (admissible_subset ts ha)

theorem unique_lift {D V : Set ℝ} {c : ℝ}
    (h : ∀ S : Set ℝ, MeasurableSet S → S ⊆ D → Admissible S →
      volume S = ENNReal.ofReal c → S =ᵐ[volume] V) :
    ∀ S : Set ℝ, NullMeasurableSet S volume → S ⊆ D → Admissible S →
      volume S = ENNReal.ofReal c → S =ᵐ[volume] V := by
  intro S hs sub ha e
  obtain ⟨T,ts,ht,eq⟩ := hs.exists_measurable_subset_ae_eq
  exact eq.symm.trans (h T ht (ts.trans sub) (admissible_subset ts ha) ((measure_congr eq).trans e))

#print axioms Sharp.lebesgue
#print axioms stability_lift
#print axioms unique_lift
end Multiples
