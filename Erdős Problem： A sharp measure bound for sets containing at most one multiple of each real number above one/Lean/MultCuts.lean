import MultBudget
import MultBounds
import MultConstructAll
import MultSmall
open Set MeasureTheory
open scoped ENNReal
namespace Multiples
theorem sharp_three (T : ℝ) (lo : 3 ≤ T) (hi : T ≤ 5) :
    Sharp (Ioc 1 T) (3/2 + max (T - 9/2) 0 / 6) := by
  refine ⟨⟨_,first_construct lo hi⟩,?_⟩
  rintro _ ⟨S,hs,sub,ha,rfl⟩
  have point := setLIntegral_mono' (μ := volume) (f := fun _ => 1)
    (g := fun y => W smallWeight y + ENNReal.ofReal (1/6) *
      (Set.Ioc (9/2) T).indicator (fun _ => (1 : ℝ≥0∞)) y)
    hs (fun y hy => third_bound (sub hy).1 (sub hy).2 hi)
  rw [setLIntegral_const, one_mul, lintegral_add_left (measurable_W smallWeight_measurable),
    lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioc),
    setLIntegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul] at point
  refine point.trans ((add_le_add
    (budget hs ha smallWeight_measurable (fun _ h => smallWeight_zero h))
    (mul_le_mul_of_nonneg_left (measure_mono (show Ioc (9/2) T ∩ S ⊆ Ioc (9/2) T from inter_subset_left)) zero_le)).trans ?_)
  rw [smallWeight_integral, Real.volume_Ioc, ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num)]
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  linarith [le_max_left (T-9/2) (0 : ℝ)]

theorem sharp_five (T : ℝ) (lo : 5 ≤ T) :
    Sharp (Ioc 1 T) (19/12 + max (min T (27/4) - 20/3) 0 / 60) := by
  refine ⟨⟨_,exchange_construct lo⟩,?_⟩
  rintro _ ⟨S,hs,sub,ha,rfl⟩
  exact (covered hs (w := weight T) (fun _ hx => large_bound (sub hx).1 (sub hx).2)).trans
    (last_budget hs ha T)

theorem volume_exchange : volume (exchange (27/4)) = ENNReal.ofReal (1141/720) := by
  have h := (exchange_measure (27/4)).2
  norm_num [max_def] at h ⊢
  exact h

theorem upper_infinite {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Ioi 1) (ha : Admissible S) :
    volume S ≤ ENNReal.ofReal (1141/720) :=
  (covered hs (w := weight (27/4)) (fun _ hx => full_bound (sub hx))).trans (total_budget hs ha)

theorem sharp_infinite : Sharp (Ioi 1) (1141/720) := by
  obtain ⟨hm,sub,ha,_⟩ := exchange_construct (T := 27/4) (by norm_num)
  refine ⟨⟨_,hm,fun _ h => (sub h).1,ha,volume_exchange⟩,?_⟩
  rintro _ ⟨S,hs,sub,ha,rfl⟩
  exact upper_infinite hs sub ha

#print axioms sharp_three
#print axioms sharp_five
#print axioms sharp_infinite
end Multiples
