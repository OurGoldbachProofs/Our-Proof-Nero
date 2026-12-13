import SymAverageWeakDone
import SymAverageConditionalTransfer
import SymAverageWeights
import SymMidpointInterface
open Filter Topology MeasureTheory
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
local notation "H" => Lp ℂ 2 P
variable {m : ℕ}
local notation "Torus" => Fin m → AddCircle (1 : ℝ)
variable {K : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [AddCommGroup K] [MeasurableAdd K] {μ : Measure K} [IsFiniteMeasure μ] {z : Ω → K}
set_option maxHeartbeats 1600000
theorem reduced_zero
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) P P)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x=x)
    (erg : Ergodic (T 1) P) (hz : MeasurePreserving z P μ)
    (eigen : ∀ (U : H ≃ₗᵢ[ℂ] H), (∀ f, ∀ᵐ x ∂P, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂P, f x = b (z x))
    (a : K) (rot : ∀ n : ℤ, ∀ᵐ x ∂P, z (T n x) = z x + n • a)
    (t : Torus) (χ : Torus → ℝ) (hc : Continuous χ)
    {A B C : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (h : Midpoint.CorrZero P T t χ A B C) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ y, proj P z A (y - n • a) * proj P z B y * proj P z C (y + n • a) ∂μ) atTop (𝓝 0) := by
  let ind := fun S : Set Ω => S.indicator (fun _ => (1 : ℝ))
  let lift := fun (S : Set Ω) (x : Ω) => proj P z S (z x)
  have im : ∀ S : Set Ω, MeasurableSet S → Measurable (ind S) :=
    fun S hs => measurable_const.indicator hs
  have lm : ∀ S : Set Ω, Measurable (lift S) := fun S => (proj_measurable P z S).comp hz.measurable
  have ib : ∀ S x, ‖ind S x‖ ≤ 1 := by
    intro S x
    by_cases hx : x ∈ S <;> simp [ind,hx]
  have lb : ∀ S x, ‖lift S x‖ ≤ 1 := by
    intro S x
    rw [Real.norm_eq_abs, abs_of_nonneg (proj_nonneg P z S (z x))]
    exact proj_le_one P z S _
  have db : ∀ S x, ‖ind S x - lift S x‖ ≤ 1 := by
    intro S x
    have h₀ := proj_nonneg P z S (z x)
    have h₁ := proj_le_one P z S (z x)
    rw [Real.norm_eq_abs, abs_le]
    by_cases hx : x ∈ S <;> simp [ind,lift,hx] <;> constructor <;> linarith
  have l := weak_left_done T hT grp idT erg hz eigen (fun x => ind A x - lift A x)
    (ind B) (ind C) ((im _ hA).sub (lm A)) (im _ hB) (im _ hC)
    (db A) (ib B) (ib C) A hA (fun _ => rfl) t χ hc
  have r := weak_right_done T hT grp idT erg hz eigen (lift A)
    (ind B) (fun x => ind C x - lift C x) (lm A) (im _ hB) ((im _ hC).sub (lm C))
    (lb A) (ib B) (db C) C hC (fun _ => rfl) t χ hc
  apply (projected_zero P T (fun n => (hT n).measurable) t χ hA hB hC h
    (lift A) (lift C) (lm A) (lm C) (lb A) (lb C) l r).congr'
  filter_upwards with N
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact congrArg (χ (n • t) * ·) (integral_transfer P hz A hB C T a n (rot _) (rot _))
#print axioms reduced_zero
end Sym.Average
