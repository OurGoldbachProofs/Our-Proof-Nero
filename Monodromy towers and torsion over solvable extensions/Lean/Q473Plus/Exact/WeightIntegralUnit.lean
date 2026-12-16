import Q473Plus.IntegralExpFactor
import Q473Plus.Exact.WeightUniformSmall
namespace Q473Plus.Exact.Words
open NormedSpace
variable {p n : ℕ} [Fact p.Prime]

theorem lift_inverse_pair {R T : Type*} [Ring R] [NormedRing T]
    [NormedAlgebra ℚ_[p] T] [CompleteSpace T] (ι : R →+* T) (inj : Function.Injective ι)
    {t : T} {x y : R} (sm : t ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (sn : -t ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (hx : exp t = ι x) (hy : exp (-t) = ι y) :
    ∃ u : Rˣ, ι u.val = exp t := by
  refine ⟨⟨x,y,inj ?_,inj ?_⟩,hx.symm⟩
  · rw [map_mul,map_one,← hx,← hy,← exp_add_of_commute_of_mem_ball
      (Commute.refl t).neg_right sm sn,add_neg_cancel,exp_zero]
  · rw [map_mul,map_one,← hx,← hy,← exp_add_of_commute_of_mem_ball
      (Commute.refl t).neg_left sn sm,neg_add_cancel,exp_zero]

theorem weight_integral_unit (Z : Matrix (Fin n) (Fin n) ℤ_[p])
    (deep : ∃ a, Z = (p : ℤ_[p])^2 • a) :
    ∃ u : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ,
      weightOperator p n u.val = exp (weightOperator p n Z) := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  obtain ⟨a,rfl⟩ := deep
  have sm := weightOperator_small p n a
  have sn := weightOperator_small p n (-a)
  rw [smul_neg,map_neg] at sn
  obtain ⟨x,hx⟩ := integral_exp_factor (weightOperator p n) (weightOperator_continuous p n)
    _ (p := p) ⟨a,rfl⟩ sm
  obtain ⟨y,hy⟩ := integral_exp_factor (weightOperator p n) (weightOperator_continuous p n)
    (-((p : ℤ_[p])^2 • a)) (p := p) ⟨-a,(smul_neg _ _).symm⟩ (by rw [map_neg]; exact sn)
  rw [map_neg] at hy
  exact lift_inverse_pair (weightOperator p n) (weightOperator_injective p n) sm sn hx hy

theorem weight_exp_choice (p n : ℕ) [Fact p.Prime] :
    ∃ e : Matrix (Fin n) (Fin n) ℤ_[p] → (Matrix (Fin n) (Fin n) ℤ_[p])ˣ,
      ∀ Z, (∀ i j, (p : ℤ_[p])^2 ∣ Z i j) →
      weightOperator p n (e Z).val = exp (weightOperator p n Z) := by
  classical
  have h (Z : Matrix (Fin n) (Fin n) ℤ_[p]) :
      ∃ u : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ, (∀ i j, (p : ℤ_[p])^2 ∣ Z i j) →
        weightOperator p n u.val = exp (weightOperator p n Z) := by
    by_cases d : ∀ i j, (p : ℤ_[p])^2 ∣ Z i j
    · choose a ha using d
      obtain ⟨u,hu⟩ := weight_integral_unit Z ⟨Matrix.of a,Matrix.ext fun i j => ha i j⟩
      exact ⟨u,fun _ => hu⟩
    exact ⟨1,fun h => (d h).elim⟩
  exact Classical.axiomOfChoice h
end Q473Plus.Exact.Words
