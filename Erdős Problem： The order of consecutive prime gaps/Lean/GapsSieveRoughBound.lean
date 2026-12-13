import GapsSieveRoughMask
import GapsSieveRoughRemove
import GapsSieveHarmonic
open Finset Filter
namespace Gaps.Sieve
noncomputable section
variable {K N W p b n : ℕ}

theorem rough_class_poly (H : Fin K → ℕ) (hp : p.Prime) (hw : ¬p ∣ W) (hN : 1 < N)
    (hn : n ≡ b [MOD W*p]) :
    raw W N H n = poly (W*p) N H (roughCoeff N p b H) n ^ 2 := by
  unfold raw
  rw [sum_insertP_y H n hp hw hN]
  have h : n ≡ b [MOD p] := hn.of_dvd (dvd_mul_left _ _)
  have ht : ∀ j, crtEntry p (H j) n = crtEntry p (H j) b := by
    intro j
    unfold crtEntry
    simp only [(h.add_right (H j)).dvd_iff (dvd_refl _)]
  simp only [ht]
  rfl

theorem rough_diag {U : ℝ} (f : (Fin K → ℕ) → ℝ)
    (hf : ∀ r ∈ box K W N, |f r| ≤ U) :
    diag W N f ≤ U^2 * (mass W N)^K := by
  unfold diag
  calc
    _ ≤ ∑ r ∈ box K W N, U^2 * ∏ i, ((r i).totient:ℝ)⁻¹ := by
      apply sum_le_sum
      intro r hr
      apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => by positivity)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf r hr) _
    _ = _ := by
      rw [← mul_sum]
      unfold box
      rw [sum_prod_piFinset (support W N) (fun (_ : Fin K) a => (a.totient:ℝ)⁻¹)]
      simp [mass]

theorem rough_mass_bound (A : ℕ) : ∀ᶠ N : ℕ in atTop, ∀ W : ℕ, 0 < W →
    (W:ℝ) ≤ (Real.log N)^A → ∀ p : ℕ, mass (W*p) N ≤ 2 * varB W N := by
  filter_upwards [harmonic_asymp (s:=1) (ε:=1) (C:=(A:ℝ)) zero_le_one zero_lt_one,
    eventually_gt_atTop 1] with N ha hn
  intro W hw hW p
  have hc : (W:ℝ) ≤ (N:ℝ)^(A:ℝ) := by
    rw [Real.rpow_natCast]
    refine hW.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) ?_ _)
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<N by positivity)]
  have h := (ha W hw hc).2
  rw [Real.rpow_one,Nat.floor_natCast] at h
  have ht : (0:ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  calc
    _ ≤ mass W N := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        obtain ⟨hd,hs,hc⟩ := mem_filter.mp hd
        exact mem_filter.mpr ⟨hd,hs,(Nat.coprime_mul_iff_right.mp hc).1⟩
      · intros; positivity
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ (W.totient:ℝ)/W by positivity)
      unfold varB
      convert hh using 1 <;> field_simp <;> ring
#print axioms rough_mass_bound
#print axioms rough_diag
#print axioms rough_class_poly
end
end Gaps.Sieve
