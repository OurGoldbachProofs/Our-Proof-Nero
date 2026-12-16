import Q484.Height.MarkedChoice
import Q484.JointCrystal.StoppedComparison

namespace Q484.JointCrystal
open Q484.Crystal Q484.Readout Q484.Height Q484.Main Q484.Stopping Filter
noncomputable section
variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]

def curveForms (r d : ℕ) (x : Col ι κ → ℂ) (H : ℕ → ℤ) (n j : ℕ) :=
  stageForms (symmetryForms (Col ι κ) (2*r)) (pureCoordinates (2*r) x) H (stageError d n) j

theorem curve_stage (r d : ℕ) (hd : d = Fintype.card (MarkWord ι κ (2*r)))
    (x : Col ι κ → ℂ) (hx : x .scalar ≠ 0) (H : ℕ → ℕ → ℤ)
    (hH : ∀ᶠ n : ℕ in atTop, ∀ i < d, H n i ≤ (2:ℤ)^n) :
    ∃ j : ℕ → ℕ, Tendsto (fun n => stageSize d n (j n)) atTop atTop ∧
      ∀ᶠ n : ℕ in atTop,
        let m := stageSize d n (j n)
        let F := curveForms r d x (H n) n (j n)
        markStopped r d x (H n) n (j n) ∧ n ≤ m ∧ n ≤ m^3 ∧
        (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^n) ∧
        ∃ v ∈ equationSpace ℂ F, ‖tensorPower (2*r) x - v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
  obtain ⟨j,ht,hs,hprev⟩ := choose_marked_sequence r d hd x hx H hH
  refine ⟨j,ht,?_⟩
  filter_upwards [hs,hprev,hH,eventually_ge_atTop 1,
    ht.eventually (stage_distance_small (κ := MarkWord ι κ (2*r)))] with n stop prev bound hn dist
  intro m F
  have hnm : n ≤ m := stageSize_ge d n (j n) hn
  have power (a : ℕ) (ha : 1 ≤ a) : n ≤ m^a :=
    hnm.trans (by simpa using Nat.pow_le_pow_right (hn.trans hnm) ha)
  have hf : ∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^n := by
    apply pure_stage_hb (2*r) x (H n) (stageError d n) (j n) _ (one_le_pow₀ (by decide))
    intro i hi
    simpa using bound i (hi.trans stop.1)
  refine ⟨stop,hnm,power 3 (by decide),hf,?_⟩
  obtain ⟨v,hv,herr⟩ := dist _ _ (H n) (stageError d n) (j n) (2^n)
    (((2:ℝ)^(2*m^5))⁻¹) (pure_stage_hs (2*r) x) hf
    (Nat.pow_le_pow_right (by decide) (power 4 (by decide))) (by positivity) le_rfl
    (fun i hi => (prev i hi).2)
  refine ⟨v,hv,herr.trans ?_⟩
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.div_le_self m 2) 5)

end
end Q484.JointCrystal
