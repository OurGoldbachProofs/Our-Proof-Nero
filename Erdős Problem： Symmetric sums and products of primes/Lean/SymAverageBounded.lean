import SymAverageUnit
import SymAverageWeakScale
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}

set_option maxHeartbeats 1600000
theorem weak_left_bounded
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (M : ℝ) (pos : 0 < M) (bu : ∀ x, |u x| ≤ M) (bv : ∀ x, |v x| ≤ M) (bw : ∀ x, |w x| ≤ M)
    (orthogonality : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, u x • b (z x) ∂P) = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) :=
by
  have scale {f : Ω → ℝ} (bound : ∀ x, |f x| ≤ M) : ∀ x, ‖M⁻¹ * f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos pos]
    exact (inv_mul_le_iff₀ pos).mpr (by simpa using bound x)
  apply unscale_weight P T u v w M pos t χ
  refine weak_left_unit T hT grp idT erg hz eigen
    (fun x => M⁻¹ * u x) (fun x => M⁻¹ * v x) (fun x => M⁻¹ * w x)
    (measurable_const.mul hu) (measurable_const.mul hv) (measurable_const.mul hw)
    (scale bu) (scale bv) (scale bw) ?_ t χ hc
  intro b hb ib
  simp_rw [mul_smul]
  rw [integral_smul, orthogonality b hb ib, smul_zero]
#print axioms weak_left_bounded
theorem weak_right_bounded
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (M : ℝ) (pos : 0 < M) (bu : ∀ x, |u x| ≤ M) (bv : ∀ x, |v x| ≤ M) (bw : ∀ x, |w x| ≤ M)
    (orthogonality : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, w x • b (z x) ∂P) = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) atTop (𝓝 0) :=
by
  have scale {f : Ω → ℝ} (bound : ∀ x, |f x| ≤ M) : ∀ x, ‖M⁻¹ * f x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos pos]
    exact (inv_mul_le_iff₀ pos).mpr (by simpa using bound x)
  apply unscale_weight P T u v w M pos t χ
  refine weak_right_unit T hT grp idT erg hz eigen
    (fun x => M⁻¹ * u x) (fun x => M⁻¹ * v x) (fun x => M⁻¹ * w x)
    (measurable_const.mul hu) (measurable_const.mul hv) (measurable_const.mul hw)
    (scale bu) (scale bv) (scale bw) ?_ t χ hc
  intro b hb ib
  simp_rw [mul_smul]
  rw [integral_smul, orthogonality b hb ib, smul_zero]
#print axioms weak_right_bounded
end Sym.Average
