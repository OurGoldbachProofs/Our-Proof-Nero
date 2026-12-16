import Q484.Spectral.PlacedInstance
import Q484.Spectral.LastFactorCost
import Q484.Spectral.PlacedMono
import Q484.Spectral.LastGeometry
import Q484.Spectral.StationFamily

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section
variable {S : Type} [Fintype S]

def wireLaw (G : OrdinarySystem S) (p : S → ℝ × ℝ) (a : ℝ) : Prop :=
  ∀ (q : Bool → S) (D : Type) [Fintype D], 0 < Fintype.card D →
    let v := G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true))
    0 < v ∧ a * (log v / log 2) =
      cartesianLength (p (q false)) (p (q true)) * (log (Fintype.card D) / log 2)

theorem wireLaw.bound {G : OrdinarySystem S} {p : S → ℝ × ℝ} {a : ℝ}
    (law : wireLaw G p a) (ha : 0 < a) (q : Bool → S) (D : Type) [Fintype D]
    (c : ℝ) (hc : (Fintype.card D : ℝ) ≤ exp (c * log 2)) :
    G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) ∈ Set.Icc 0
      (exp (cartesianLength (p (q false)) (p (q true)) * c * log 2 / a)) := by
  refine ⟨G.placedNonneg _ _ _, ?_⟩
  by_cases hd : 0 < Fintype.card D
  · obtain ⟨hv, he⟩ := law q D hd
    have hl := Real.log_le_log (by exact_mod_cast hd : (0 : ℝ) < Fintype.card D) hc
    rw [Real.log_exp] at hl
    rw [← Real.log_le_log_iff hv (exp_pos _), Real.log_exp, le_div_iff₀ ha]
    have h2 : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have h := congrArg (fun x : ℝ => x * log 2) he
    simp only [mul_assoc, div_mul_cancel₀ _ h2] at h
    rw [mul_comm _ a, h, mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg _)
  · haveI : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    have hz : incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true)) = 0 := by
      funext x
      exact isEmptyElim (((incidenceEquiv q (fun _ => D)).symm x) false)
    unfold OrdinarySystem.placed
    rw [hz, G.zero]
    exact (exp_pos _).le

theorem wireLaw.lengthBound {G : OrdinarySystem S} {p : S → ℝ × ℝ} {a : ℝ}
    (law : wireLaw G p a) (ha : 0 < a) (q : Bool → S) (D : Type) [Fintype D]
    (L : ℝ) (hl : cartesianLength (p (q false)) (p (q true)) ≤ L)
    (c : ℝ) (hc : (Fintype.card D : ℝ) ≤ exp c) :
    G.placed q (fun _ => D) (fun y => wireEnd (y false) (y true)) ∈ Set.Icc 0
      (exp (L * c / a)) := by
  refine ⟨G.placedNonneg _ _ _, ?_⟩
  by_cases hd : 0 < Fintype.card D
  · have h2 : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    have hc0 : 0 ≤ c := Real.one_le_exp_iff.mp
      (le_trans (by exact_mod_cast (show 1 ≤ Fintype.card D from hd)) hc)
    have h := (law.bound ha q D (c / log 2) (by rwa [div_mul_cancel₀ _ h2])).2
    rw [mul_assoc, div_mul_cancel₀ _ h2] at h
    exact h.trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl hc0) ha.le))
  · haveI : IsEmpty D := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hd)
    have hz : incidenceTensor q (fun _ => D) (fun y => wireEnd (y false) (y true)) = 0 := by
      funext x
      exact isEmptyElim (((incidenceEquiv q (fun _ => D)).symm x) false)
    unfold OrdinarySystem.placed
    rw [hz, G.zero]
    exact (exp_pos _).le

end
end Q484.Spectral

