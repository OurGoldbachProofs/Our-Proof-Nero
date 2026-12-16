import Q484.FourierCut.IBP
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory UnitAddTorus AddCircle

namespace Q484.FourierCut
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

variable {d : Type*} [Fintype d] {f : UnitAddTorus d → ℂ} {B C : ℝ}

private theorem norm_monomial (n : d → ℤ) (x : UnitAddTorus d) :
    ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem norm_mFourierCoeff_le (hb : ∀ x, ‖f x‖ ≤ B) (n : d → ℤ) :
    ‖mFourierCoeff f n‖ ≤ B := by
  unfold mFourierCoeff
  refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ ?_)).trans ?_
  · intro x
    rw [norm_smul, norm_monomial, one_mul]
    exact hb x
  · simp

variable [DecidableEq d]

private theorem monomial_translate (n : d → ℤ) (i : d) (x : UnitAddTorus d)
    (t : UnitAddCircle) :
    mFourier n (x + Pi.single i t) = mFourier n x * fourier (n i) t := by
  have he (k : ℤ) (u v : UnitAddCircle) :
      fourier k (u + v) = fourier k u * fourier k v := by
    simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, he, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, fourier_eval_zero]
  · simp

/-- Average the translated integrand along one full coordinate circle. -/
theorem mFourierCoeff_slice (hf : Continuous f) (n : d → ℤ) (i : d) :
    mFourierCoeff f n = ∫ x : UnitAddTorus d, mFourier (-n) x *
      fourierCoeff (fun t : UnitAddCircle => f (x + Pi.single i t)) (n i) := by
  let g := fun x : UnitAddTorus d => mFourier (-n) x * f x
  have hg : Continuous g := (mFourier (-n)).continuous.mul hf
  have hs : Continuous (fun t : UnitAddCircle => (Pi.single i t : UnitAddTorus d)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simp only [Pi.single_eq_of_ne hj]
      exact continuous_const
  have hc : Continuous (fun p : UnitAddCircle × UnitAddTorus d => g (p.2 + Pi.single i p.1)) :=
    hg.comp (continuous_snd.add (hs.comp continuous_fst))
  calc
    mFourierCoeff f n = ∫ _ : UnitAddCircle, ∫ x : UnitAddTorus d, g x := by
      rw [integral_const, probReal_univ, one_smul]
      rfl
    _ = ∫ t : UnitAddCircle, ∫ x : UnitAddTorus d, g (x + Pi.single i t) := by
      apply integral_congr_ae
      exact ae_of_all _ fun t => (integral_add_right_eq_self g (Pi.single i t)).symm
    _ = ∫ x : UnitAddTorus d, ∫ t : UnitAddCircle, g (x + Pi.single i t) := by
      apply integral_integral_swap
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only [fourierCoeff]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      simp only [g, monomial_translate, Pi.neg_apply, smul_eq_mul, mul_assoc]

theorem norm_mFourierCoeff_le_of_slice (hf : Continuous f) (n : d → ℤ) (i : d)
    (h : ∀ x : UnitAddTorus d, ‖fourierCoeff
      (fun t : UnitAddCircle => f (x + Pi.single i t)) (n i)‖ ≤ B) :
    ‖mFourierCoeff f n‖ ≤ B := by
  rw [mFourierCoeff_slice hf n i]
  refine (norm_integral_le_of_norm_le_const (C := B) (ae_of_all _ ?_)).trans ?_
  · intro x
    rw [norm_mul, norm_monomial, one_mul]
    exact h x
  · simp

private theorem coeff_unit_real (g : UnitAddCircle → ℂ) (m : ℤ) :
    fourierCoeff g m =
      fourierCoeffOn (show (0 : ℝ) < 1 from zero_lt_one)
        (fun t : ℝ => g (t : UnitAddCircle)) m := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0,
    sub_zero, zero_add]

private theorem periodic_unit_real (g : UnitAddCircle → ℂ) :
    Function.Periodic (fun t : ℝ => g (t : UnitAddCircle)) 1 := by
  intro t
  dsimp only
  rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]

private theorem norm_coeff_unit_bound {q : ℕ} {m : ℤ} (g : UnitAddCircle → ℂ)
    (hn : m ≠ 0) (hd : ContDiff ℝ q (fun t : ℝ => g (t : UnitAddCircle)))
    (hb : ∀ t : ℝ, ‖iteratedDeriv q (fun u : ℝ => g (u : UnitAddCircle)) t‖ ≤ B * C ^ q) :
    ‖fourierCoeff g m‖ ≤ B * (C / (m.natAbs : ℝ)) ^ q := by
  rw [coeff_unit_real g m]
  exact norm_fourierCoeffOn_le_div_pow (q := q) (n := m) (B := B) (C := C)
    (f := fun t : ℝ => g (t : UnitAddCircle)) hd (periodic_unit_real g) hn hb

private theorem norm_coeff_unit_bound_all {X : Type*} {q : ℕ} {m : ℤ}
    (g : X → UnitAddCircle → ℂ) (hn : m ≠ 0)
    (hd : ∀ x, ContDiff ℝ q (fun t : ℝ => g x (t : UnitAddCircle)))
    (hb : ∀ x (t : ℝ), ‖iteratedDeriv q (fun u : ℝ => g x (u : UnitAddCircle)) t‖ ≤ B * C ^ q) :
    ∀ x, ‖fourierCoeff (g x) m‖ ≤ B * (C / (m.natAbs : ℝ)) ^ q :=
  fun x => norm_coeff_unit_bound (q := q) (m := m) (B := B) (C := C) (g x) hn (hd x) (hb x)

set_option maxHeartbeats 800000 in
theorem norm_mFourierCoeff_le_div_pow {q : ℕ} (hf : Continuous f) (n : d → ℤ)
    (i : d) (hn : n i ≠ 0)
    (hd : ∀ x : UnitAddTorus d, ContDiff ℝ q
      (fun t : ℝ => f (x + Pi.single i (t : UnitAddCircle))))
    (hb : ∀ (x : UnitAddTorus d) (t : ℝ),
      ‖iteratedDeriv q (fun u : ℝ => f (x + Pi.single i (u : UnitAddCircle))) t‖ ≤ B * C ^ q) :
    ‖mFourierCoeff f n‖ ≤ B * (C / ((n i).natAbs : ℝ)) ^ q := by
  have h := norm_coeff_unit_bound_all (X := UnitAddTorus d) (q := q) (m := n i)
    (B := B) (C := C) (fun (x : UnitAddTorus d) (t : UnitAddCircle) =>
      f (x + Pi.single i t)) hn
  exact norm_mFourierCoeff_le_of_slice (f := f)
    (B := B * (C / ((n i).natAbs : ℝ)) ^ q) hf n i (h hd hb)

end
end Q484.FourierCut
