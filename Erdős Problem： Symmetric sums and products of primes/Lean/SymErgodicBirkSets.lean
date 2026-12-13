import SymErgodicBirkSetsBridge
import SymErgodicBirk
open Filter MeasureTheory
open scoped Topology Classical
namespace SymPrime
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {E G : Set Ω}


theorem freq_both (h : Ergodic (shift 1) μ) (hE : MeasurableSet E) :
    freq μ shift E (fun n => n) ∧ freq μ shift E (fun n => -(n:ℤ)) := by
  have result (a : ℤ) (ha : Ergodic (shift a) μ) : TimeAverage μ a E := by
    have hf : Integrable (E.indicator fun _ => (1:ℝ)) μ := (integrable_const _).indicator hE
    unfold TimeAverage
    have hu := birk ha hf
    rw [integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at hu
    exact hu
  exact ⟨by simpa using single_freq (result 1 h),
    by simpa using single_freq (result (-1) (shift_neg_ergodic h))⟩

theorem visits (h : Ergodic (shift 1) μ) (hE : MeasurableSet E) (pos : 0 < μ.real E) :
    ∀ᵐ x ∂μ, ∀ C : ℕ, (∃ j : ℕ, C ≤ j ∧ shift (j:ℤ) x ∈ E) ∧
      ∃ j : ℕ, C ≤ j ∧ shift (-(j:ℤ)) x ∈ E := by
  obtain ⟨p,n⟩ := freq_both h hE
  filter_upwards [visits_of_freq pos p, visits_of_freq pos n] with x hp hn C
  exact ⟨hp C,hn C⟩

theorem frequency (h : Ergodic (shift 1) μ) (hG : MeasurableSet G)
    (small : μ.real Gᶜ < 1/1000) :
    ∀ᵐ x ∂μ, ∀ᶠ r : ℕ in atTop,
      ((Finset.Icc (-(3*(r:ℤ))) (3*(r:ℤ))).filter (fun z => shift z x ∉ G)).card ≤ r/60 :=
  visit_bound small (freq_both h hG.compl).1 (freq_both h hG.compl).2
#print axioms visits
#print axioms frequency
end SymPrime
