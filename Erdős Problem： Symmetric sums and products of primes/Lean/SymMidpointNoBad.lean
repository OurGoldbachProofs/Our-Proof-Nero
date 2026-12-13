import SymMidpointFactor
import SymReturns
import SymErgodicBirkSub
import SymTransfer
import SymAvoid
import SymStationaryInvariant
open MeasureTheory Filter Topology SymPrime
namespace Sym.Midpoint

theorem no_bad_of_average (P : Measure Ω) [IsProbabilityMeasure P] (erg : Ergodic (shift 1) P)
    (avg : AverageLaw P) (mon : ∀ᵐ ω ∂P, ω 0 = 0 ∧ Monotone ω)
    (hi : Integrable (fun ω : Ω => ω 1) P)
    (avoid : ∀ D r q M : ℕ, 0 < D → D + 1 < r → r < q → 0 < M →
      Tendsto (fun s => P {ω | near D r q M s ω}) atTop (𝓝 0))
    {R : Set ℕ} (hr : Bohr R) {σ : ℝ} (hs : σ=1 ∨ σ=-1) (B : ℝ) :
    P {ω | bad R σ B ω} = 0 := by
  by_contra hn
  have sub := sublinear erg (mon.mono fun _ h => h.1) hi
  have inv := stationary_all erg.toMeasurePreserving
  have ha : 0 ≤ ∫ ω : Ω, ω 1 ∂P := by
    apply integral_nonneg_of_ae
    filter_upwards [mon] with ω h
    exact h.1.ge.trans (h.2 (show (0:ℤ) ≤ 1 by norm_num))
  have realpos : 0 < P.real {ω | bad R σ B ω} :=
    ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨f,hf,eq⟩ := transfer erg inv (mon.mono fun _ h => h.symm) sub hr hs realpos
  obtain ⟨d,L,π,α,A,ma,pa,rot,hold⟩ :=
    factor_of_average P inv avg hr hf (SymTransfer.measurableBad R σ B)
      (pos_of_ne_zero hn) (fun _ h => h) eq
  have sign : |σ| = 1 := by rcases hs with rfl | rfl <;> norm_num
  exact SymReturns.conflict (fun n => inv n) ha sign eq ma pa rot hold near_measurable avoid

#print axioms no_bad_of_average
end Sym.Midpoint
