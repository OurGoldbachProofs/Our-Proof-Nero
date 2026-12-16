import Q473Plus.Lie.ExpDifference
import Q473Plus.Lie.ChangeLattice
namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_unit (ι : A →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : A, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (Y : A) (hy : ∃ a : A, Y = (p : ℤ_[p])^2 • a) :
    ∃ u : Aˣ, ι (u : A) = exp (ι Y) ∧ ∃ a : A, (u : A) - 1 = (p : ℤ_[p])^2 • a := by
  have zero : ι 0 ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    simpa only [smul_zero] using small 0
  have integral (b : A) : ∃ z : A, ι (1+(p : ℤ_[p])^2 • z) =
      exp (ι ((p : ℤ_[p])^2 • b)) := by
    obtain ⟨z,hz⟩ := exp_difference ι cont 2 ((p : ℤ_[p])^2 • b) 0
      ⟨(p : ℤ_[p]) • b,by rw [smul_smul,pow_two]⟩ ⟨0,by simp⟩
      ⟨b,by rw [sub_zero]⟩ (small b) zero
    rw [map_zero,exp_zero] at hz
    exact ⟨z,by rw [map_add,map_one,← hz]; abel⟩
  obtain ⟨b,rfl⟩ := hy
  obtain ⟨z,hz⟩ := integral b
  obtain ⟨w,hw⟩ := integral (-b)
  have sm := small (-b)
  rw [smul_neg,map_neg] at sm hw
  let x := ι ((p : ℤ_[p])^2 • b)
  have a : exp x * exp (-x) = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl x).neg_right (small b) sm,
      add_neg_cancel,exp_zero]
  have a' : exp (-x) * exp x = 1 := by
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl x).neg_left sm (small b),
      neg_add_cancel,exp_zero]
  exact ⟨⟨1+(p : ℤ_[p])^2 • z,1+(p : ℤ_[p])^2 • w,
    inj (by rw [map_mul,hz,hw,map_one]; exact a),
    inj (by rw [map_mul,hz,hw,map_one]; exact a')⟩,hz,z,by
      change 1+(p : ℤ_[p])^2 • z - 1 = _
      abel⟩

end Q473Plus.Lie
