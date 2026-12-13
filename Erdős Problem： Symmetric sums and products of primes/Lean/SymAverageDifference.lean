import SymAverageBounded
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}

set_option maxHeartbeats 1600000
theorem projected_difference
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (u v w : Ω → ℝ) (U W : K → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hU : Measurable U) (hW : Measurable W)
    (M : ℝ) (pos : 0 < M)
    (bu : ∀ x, |u x| ≤ M) (bv : ∀ x, |v x| ≤ M) (bw : ∀ x, |w x| ≤ M)
    (bU : ∀ x, |U x| ≤ M) (bW : ∀ x, |W x| ≤ M)
    (ou : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, (u x - U (z x)) • b (z x) ∂P) = 0)
    (ow : ∀ b : K → ℂ, Measurable b → Integrable b μ → (∫ x, (w x - W (z x)) • b (z x) ∂P) = 0)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ =>
      ((N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
        ∫ p, u (T (-(n:ℤ)) p) * v p * w (T n p) ∂P) -
      ((N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
        ∫ p, U (z (T (-(n:ℤ)) p)) * v p * W (z (T n p)) ∂P)) atTop (𝓝 0) := by
  have h1 := weak_left_bounded T hT grp idT erg hz eigen
    (fun x => u x - U (z x)) v w (hu.sub (hU.comp hz.measurable)) hv hw
    (M+M) (by positivity) (fun x => (abs_sub _ _).trans (add_le_add (bu _) (bU _)))
    (fun x => (bv x).trans (by linarith)) (fun x => (bw x).trans (by linarith)) ou t χ hc
  have h2 := weak_right_bounded T hT grp idT erg hz eigen
    (fun x => U (z x)) v (fun x => w x - W (z x)) (hU.comp hz.measurable) hv
    (hw.sub (hW.comp hz.measurable)) (M+M) (by positivity)
    (fun x => (bU (z x)).trans (by linarith)) (fun x => (bv x).trans (by linarith))
    (fun x => (abs_sub _ _).trans (add_le_add (bw _) (bW _))) ow t χ hc
  have hi : ∀ (f g : Ω → ℝ), Measurable f → Measurable g →
      (∀ x, |f x| ≤ M) → (∀ x, |g x| ≤ M) →
      Integrable (fun x => f x * v x * g x) P := by
    intro f g hf hg bf bg
    apply Integrable.of_bound ((hf.mul hv).mul hg).aestronglyMeasurable (M*M*M)
    filter_upwards with x
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (mul_le_mul (bf x) (bv x) (abs_nonneg _) pos.le)
      (bg x) (abs_nonneg _) (by positivity)
  have h := h1.add h2
  rw [add_zero] at h
  apply h.congr'
  filter_upwards with N
  simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  have i1 := hi _ _ (hu.comp (hT (-(n:ℤ))).measurable) (hw.comp (hT n).measurable)
    (fun x => bu _) (fun x => bw _)
  have i2 := hi _ _ ((hU.comp hz.measurable).comp (hT (-(n:ℤ))).measurable)
    (hw.comp (hT n).measurable) (fun x => bU _) (fun x => bw _)
  have i3 := hi _ _ ((hU.comp hz.measurable).comp (hT (-(n:ℤ))).measurable)
    ((hW.comp hz.measurable).comp (hT n).measurable) (fun x => bU _) (fun x => bW _)
  simp only [Function.comp_def] at i1 i2 i3
  simp only [sub_mul,mul_sub,integral_sub i1 i2,integral_sub i2 i3]
  ring
#print axioms projected_difference
end Sym.Average
