import MultArithmetic
import MultCuts
import MultBorel
import MultPositive
import MultDiff
open Set MeasureTheory Filter
open scoped ENNReal symmDiff
namespace Multiples

/-- The four ranges of the exact maximum, including the unrestricted upper cutoff. -/
theorem maximum :
    (∀ T : ℝ, 1 ≤ T → T ≤ 2 → LebesgueSharp (Ioc 1 T) (T - 1)) ∧
    (∀ T : ℝ, 2 ≤ T → T ≤ 3 → LebesgueSharp (Ioc 1 T) (T / 2)) ∧
    (∀ T : ℝ, 3 ≤ T → T ≤ 5 → LebesgueSharp (Ioc 1 T) (3/2 + max (T - 9/2) 0 / 6)) ∧
    (∀ T : ℝ, 5 ≤ T → LebesgueSharp (Ioc 1 T) (19/12 + max (min T (27/4) - 20/3) 0 / 60)) ∧
    LebesgueSharp (Ioi 1) (1141/720) :=
  ⟨fun T h k => (sharp_one T h k).lebesgue, fun T h k => (sharp_two T h k).lebesgue,
   fun T h k => (sharp_three T h k).lebesgue, fun T h => (sharp_five T h).lebesgue,
   sharp_infinite.lebesgue⟩

theorem positive_maximum : LebesgueSharp (Ioi 0) (1861/720) :=
  (sharp_positive sharp_infinite).lebesgue

theorem finite_above_one {S : Set ℝ} (hs : NullMeasurableSet S volume)
    (sub : S ⊆ Ioi 1) (ha : Admissible S) : volume S ≠ ∞ :=
  ne_of_lt (lt_of_le_of_lt (sharp_infinite.lebesgue.2 ⟨S,hs,sub,ha,rfl⟩)
    ENNReal.ofReal_lt_top)

theorem extremal_real : volume.real (exchange (27/4)) = 1141/720 := by
  rw [Measure.real,volume_exchange,ENNReal.toReal_ofReal (by norm_num)]

private theorem borel_stability (S : Set ℝ) (hs : MeasurableSet S)
    (sub : S ⊆ Ioi 1) (ha : Admissible S) :
    volume.real (S ∆ exchange (27/4)) ≤ 4200 * (1141/720 - volume.real S) := by
  have low : volume.real S ≤ 1141/720 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper_infinite hs sub ha)
    rwa [ENNReal.toReal_ofReal (by norm_num)] at h
  exact diff_bound hs (exchange_measure _).1 (finite_above_one hs.nullMeasurableSet sub ha)
    (by rw [volume_exchange]; exact ENNReal.ofReal_ne_top) extremal_real low
    (excess_real hs ha (fun _ h => full_bound (sub h)) (fun _ h => outside_bound (sub h)))

theorem stability (S : Set ℝ) (hs : NullMeasurableSet S volume)
    (sub : S ⊆ Ioi 1) (ha : Admissible S) :
    volume.real (S ∆ exchange (27/4)) ≤ 4200 * (1141/720 - volume.real S) :=
  stability_lift borel_stability S hs sub ha

private theorem borel_unique (S : Set ℝ) (hs : MeasurableSet S)
    (sub : S ⊆ Ioi 1) (ha : Admissible S) (he : volume S = ENNReal.ofReal (1141/720)) :
    S =ᵐ[volume] exchange (27/4) := by
  apply diff_unique hs (exchange_measure _).1 (finite_above_one hs.nullMeasurableSet sub ha)
    (by rw [volume_exchange]; exact ENNReal.ofReal_ne_top)
  · rw [Measure.real,Measure.real,volume_exchange,he]
  · rw [extremal_real]
    exact borel_stability S hs sub ha

theorem unique_above_one (S : Set ℝ) (hs : NullMeasurableSet S volume)
    (sub : S ⊆ Ioi 1) (ha : Admissible S) (he : volume S = ENNReal.ofReal (1141/720)) :
    S =ᵐ[volume] exchange (27/4) :=
  unique_lift borel_unique S hs sub ha he

theorem unique_half_line (S : Set ℝ) (hs : NullMeasurableSet S volume)
    (sub : S ⊆ Ioi 0) (ha : Admissible S) (he : volume S = ENNReal.ofReal (1861/720)) :
    S =ᵐ[volume] (Ioc 0 1 ∪ exchange (27/4)) :=
  unique_lift (unique_positive sharp_infinite borel_unique) S hs sub ha he

theorem counterexample :
    NullMeasurableSet baseSet volume ∧ baseSet ⊆ Ioi 1 ∧ Admissible baseSet ∧
    volume baseSet = ENNReal.ofReal (19/12) ∧ ENNReal.ofReal (3/2) < volume baseSet := by
  refine ⟨MeasurableSet.nullMeasurableSet (by unfold baseSet; measurability),
    ?_,base_admissible,volume_baseSet,?_⟩
  · rintro x ((h|h)|h) <;> change 1 < x <;> linarith [h.1]
  · rw [volume_baseSet]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

#print axioms maximum
#print axioms positive_maximum
#print axioms stability
#print axioms unique_above_one
#print axioms unique_half_line
#print axioms counterexample
end Multiples
