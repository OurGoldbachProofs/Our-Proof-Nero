import MultMain
import MultOriginalWeight
open Set MeasureTheory
open scoped ENNReal
namespace Multiples

/-- Counting the positive integral multiples is equivalent to pairwise uniqueness. -/
theorem admissible_iff (S : Set ℝ) : Admissible S ↔
    ∀ x : ℝ, 1 < x → (∑' m : ℕ, S.indicator (fun _ => (1 : ℝ≥0∞)) (((m+1 : ℕ) : ℝ)*x)) ≤ 1 := by
  classical
  constructor
  · intro ha x hx
    by_cases h : ∃ m : ℕ, (((m+1 : ℕ) : ℝ)*x) ∈ S
    · obtain ⟨m,hm⟩ := h
      rw [tsum_eq_single m, indicator_of_mem hm]
      · intro i hi
        exact indicator_of_notMem (fun he =>
          hi (Nat.succ.inj (ha x hx _ _ (by omega) (by omega) he hm))) _
    · push Not at h
      simp only [indicator_of_notMem (h _), tsum_zero, le_refl, zero_le]
  · intro h x hx m n hm hn hmx hnx
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    by_contra hne
    have nm : m ≠ n := fun e => hne (congrArg Nat.succ e)
    have b := (sum_le_tsum (f := fun i : ℕ => S.indicator (fun _ => (1 : ℝ≥0∞))
      (((i+1 : ℕ) : ℝ)*x)) ({m,n} : Finset ℕ)).trans (h x hx)
    rw [Finset.sum_pair nm,indicator_of_mem hmx,indicator_of_mem hnx] at b
    norm_num at b

theorem extremiser_half_line :
    NullMeasurableSet (Ioc 0 1 ∪ exchange (27/4)) volume ∧
    Ioc 0 1 ∪ exchange (27/4) ⊆ Ioi 0 ∧ Admissible (Ioc 0 1 ∪ exchange (27/4)) ∧
    volume (Ioc 0 1 ∪ exchange (27/4)) = ENNReal.ofReal (1861/720) := by
  obtain ⟨hs,sub,ha,_⟩ := exchange_construct (T := 27/4) (by norm_num)
  refine ⟨(measurableSet_Ioc.union hs).nullMeasurableSet, ?_, ?_, ?_⟩
  · rintro x (h|h)
    · exact h.1
    · exact lt_trans zero_lt_one (sub h).1
  · intro x hx m n hm hn hmx hnx
    have above (i : ℕ) (hi : 0 < i) : 1 < (i : ℝ) * x :=
      hx.trans_le (le_mul_of_one_le_left (by linarith) (by exact_mod_cast (show 1 ≤ i from hi)))
    exact ha x hx m n hm hn (hmx.resolve_left fun h => (above m hm).not_ge h.2)
      (hnx.resolve_left fun h => (above n hn).not_ge h.2)
  · have dis : Disjoint (Ioc 0 1) (exchange (27/4)) :=
      Set.disjoint_left.mpr fun _ h k => (sub k).1.not_ge h.2
    rw [measure_union dis hs, Real.volume_Ioc,volume_exchange,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

#print axioms admissible_iff
#print axioms extremiser_half_line
end Multiples
