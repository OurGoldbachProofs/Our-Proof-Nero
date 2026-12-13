import MultDefs

open Set MeasureTheory
open scoped ENNReal
namespace Multiples

private theorem partition_positive {S : Set ℝ} (sub : S ⊆ Ioi 0) :
    S = (S ∩ Ioc 0 1) ∪ (S ∩ Ioi 1) := by
  ext x
  constructor
  · intro hx
    rcases le_or_gt x 1 with h|h
    · exact Or.inl ⟨hx,sub hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  · rintro (h|h) <;> exact h.1

private theorem sum_positive {S : Set ℝ} (meas : MeasurableSet S) (sub : S ⊆ Ioi 0) :
    volume S = volume (S ∩ Ioc 0 1) + volume (S ∩ Ioi 1) := by
  refine (congrArg volume (partition_positive sub)).trans
    (measure_union ?_ (meas.inter measurableSet_Ioi))
  exact Set.disjoint_left.mpr fun _ a b => not_lt_of_ge a.2.2 b.2

private theorem positive_bound_sum :
    volume (Ioc (0 : ℝ) 1) + ENNReal.ofReal (1141/720) = ENNReal.ofReal (1861/720) := by
  rw [Real.volume_Ioc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem restrict_above {S : Set ℝ} (adm : Admissible S) :
    Admissible (S ∩ Ioi 1) :=
  fun x hx m n hm hn mx nx => adm x hx m n hm hn mx.1 nx.1

private theorem adjoin_below {S : Set ℝ} (adm : Admissible S) :
    Admissible (Ioc 0 1 ∪ S) := by
  intro x hx m n hm hn mx nx
  have above (i : ℕ) (hi : 0 < i) : 1 < (i : ℝ) * x := by
    have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i from hi)
    exact hx.trans_le (le_mul_of_one_le_left (by linarith) hi')
  exact adm x hx m n hm hn (mx.resolve_left fun h => (above m hm).not_ge h.2)
    (nx.resolve_left fun h => (above n hn).not_ge h.2)

theorem sharp_positive (sharp : Sharp (Ioi 1) (1141/720)) :
    Sharp (Ioi 0) (1861/720) := by
  constructor
  · obtain ⟨S,meas,sub,adm,eq⟩ := sharp.1
    refine ⟨Ioc 0 1 ∪ S,measurableSet_Ioc.union meas,?_,adjoin_below adm,?_⟩
    · rintro x (hx|hx)
      · exact hx.1
      · exact lt_trans (zero_lt_one : (0 : ℝ) < 1) (show 1 < x from sub hx)
    · have hd : Disjoint (Ioc 0 1) S :=
        Set.disjoint_left.mpr fun _ a b => not_lt_of_ge a.2 (sub b)
      rw [measure_union hd meas,eq,positive_bound_sum]
  · rintro _ ⟨S,meas,sub,adm,rfl⟩
    rw [sum_positive meas sub,← positive_bound_sum]
    exact add_le_add (measure_mono inter_subset_right)
      (sharp.2 ⟨_,meas.inter measurableSet_Ioi,inter_subset_right,restrict_above adm,rfl⟩)

theorem unique_positive (sharp : Sharp (Ioi 1) (1141/720))
    (unique : ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioi 1 → Admissible S →
      volume S = ENNReal.ofReal (1141/720) → S =ᵐ[volume] exchange (27/4))
    (S : Set ℝ) (meas : MeasurableSet S) (sub : S ⊆ Ioi 0) (adm : Admissible S)
    (eq : volume S = ENNReal.ofReal (1861/720)) :
    S =ᵐ[volume] (Ioc 0 1 ∪ exchange (27/4)) := by
  have low : volume (S ∩ Ioc 0 1) ≤ volume (Ioc (0 : ℝ) 1) := measure_mono inter_subset_right
  have high : volume (S ∩ Ioi 1) ≤ ENNReal.ofReal (1141/720) :=
    sharp.2 ⟨_,meas.inter measurableSet_Ioi,inter_subset_right,restrict_above adm,rfl⟩
  have finite : volume (Ioc (0 : ℝ) 1) ≠ ∞ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  rw [sum_positive meas sub,← positive_bound_sum] at eq
  have full : volume (Ioc (0 : ℝ) 1) ≤ volume (S ∩ Ioc 0 1) :=
    (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      (eq.ge.trans (add_le_add le_rfl high))
  have attained : volume (S ∩ Ioi 1) = ENNReal.ofReal (1141/720) :=
    le_antisymm high ((ENNReal.add_le_add_iff_left finite).mp
      (eq.ge.trans (add_le_add low le_rfl)))
  rw [partition_positive sub]
  exact ae_eq_set_union
    (ae_eq_of_subset_of_measure_ge inter_subset_right full
      (meas.inter measurableSet_Ioc).nullMeasurableSet finite)
    (unique _ (meas.inter measurableSet_Ioi) inter_subset_right (restrict_above adm) attained)

#print axioms sharp_positive
#print axioms unique_positive
end Multiples
