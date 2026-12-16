import Q484.Spectral.PlanarInput
import Q484.Criterion.StationObjective

namespace Q484.TraceFull
open Q484.Spectral Q484.Upper Q484.Criterion Real
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem planarValueUpper {Γ : Type*} {s d : ℕ} {U : ℝ}
    (P : PlanarInput Γ) (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (t : ℕ) :
    stationObjective (P.stations hs hu hsize) d t (identityPower s d t) ≤ 10 * t * U := by
  letI := P.inhabitedSystems
  let F := P.stations hs hu hsize
  have hl := div_nonneg
    (Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d from hd)))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have upper := (systemBounds (t := t) (imageSystem F.chain d t) hd F.scale F.bounds.1).2.2
  refine upper.trans ?_
  calc
    _ ≤ 2 * (t * (3 * (s : ℝ) + 2 * (log d / log 2))) :=
      mul_le_mul_of_nonneg_right F.bounds.2 (by positivity)
    _ ≤ 2 * (t * (5 * U)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith only [hsize, hdU]) (Nat.cast_nonneg t))
        (by norm_num)
    _ = 10 * t * U := by ring

set_option maxHeartbeats 2200000 in
theorem planarBase {Γ : Type*} {s d t : ℕ} {U γ : ℝ}
    (P : PlanarInput Γ) (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2) :
    let w := stationObjective (P.stations hs hu hsize) d t (identityPower s d t) - t * γ / 2
    0 ≤ w ∧ w ≤ 10 * t * U ∧
      ∀ C H : ℝ, C + H ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹ →
        1 ≤ (s : ℝ) - 2 * H →
        (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) ≤ w := by
  intro w
  letI := P.inhabitedSystems
  have h8 : 8 ≤ U := by linarith
  have hl := div_nonneg
    (Real.log_nonneg (show (1 : ℝ) ≤ d by exact_mod_cast (show 1 ≤ d from hd)))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have bound : ∀ C H : ℝ, C + H ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹ →
      1 ≤ (s : ℝ) - 2 * H →
      (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U C H i.val) ≤ w := by
    intro C H hdim hgap
    let node := P.node hs hu hsize Unit 0 C H hd hdU ht
    have h := nodeStationSaving (Classical.choice node.ideal) node.ha hs h8 hsize hg hdim hgap
    rw [mul_add, ← mul_div_assoc] at h
    exact le_sub_iff_add_le.mpr h
  refine ⟨?_, ?_, bound⟩
  · have hx := stationAbscissa_bounds hs h8 hsize
    refine (edgeExpense_nonneg (t := t) (C := 0) (H := 0) le_rfl le_rfl hx.2.1
      hx.2.2.2.2).trans (bound 0 0 ?_ ?_)
    · have h0 : 0 ≤ (U ^ 100)⁻¹ := by positivity
      linarith [Nat.cast_nonneg (α := ℝ) s]
    · have h1 : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
      linarith
  · have hγ := (stationSlack h8 hsize hg).1
    exact (sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg t) hγ)
      (by norm_num : (0 : ℝ) ≤ 2))).trans (planarValueUpper P hs hu hsize hd hdU t)

end Q484.TraceFull
