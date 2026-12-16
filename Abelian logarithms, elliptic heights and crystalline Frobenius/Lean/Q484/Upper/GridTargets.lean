import Q484.Upper.SelectedFrequency
import Q484.Stopping.SelectedSide
import Q484.Upper.FrequencyPackage
import Q484.Stopping.SelectedPhysicalTarget
import Q484.Stopping.TargetTolerance
import Q484.Scales.Paper

namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

def GridTargets {ι : Type} [Fintype ι] {w k d c : ℕ}
    (m D : ℕ) (a : ℝ) (r₀ : (Fin k → Fin d) ≃ ι)
    (target : (Fin k → Fin d) → ℂ) (A : Matrix ι (Fin w) ℤ) (enum : Fin c ≃ ι) : Prop :=
  let ε := (2:ℝ)^(-(m:ℝ)^4)/3
  let A₀ := A.submatrix r₀ id
  let q₀ := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) (1/2)
  (∀ i, 0 < q₀ i) ∧
  ∃ u : Fin w → ℂ,

        ∀ {N : ℕ} [NeZero N] [∀ i, NeZero (N*q₀ i)], N = m^k →
        ∀ {G : Type} [AddCommGroup G] [Finite G] (S T : AddSubgroup G), S.index = m →
        let d₀ := (S ⊔ T).index
        ∀ (a₁ : Fin w),
        ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (full : Finset σ),
        ∃ M : ℕ,
        (∀ i, (if i = a₁ then tileRows d₀ (∏ j, q₀ j) else 1) * (N * q₀ i) ≤ M) ∧
        (∀ j, ∀ x ∈ gridFrequencySet N d₀ q₀ a₁,
          ‖gridLabelB full (fun _ => u) j x‖ + ((gridFrequencySet N d₀ q₀ a₁).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(x i : ℂ)‖ ≤
              (2:ℝ)^(m^4)) ∧
        ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ)*u i‖ +
          ((gridFrequencySet N d₀ q₀ a₁).card : ℝ)^2 * (3*ε) * (2*(M : ℝ)+1)^Fintype.card (Fin w) *
            ∑ i, ‖(A₀ g i : ℂ)‖ ≤ (2:ℝ)^(-4*precision a m D)

set_option maxHeartbeats 2500000 in
theorem selectedGridTargets {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    {k p b c : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k (2 * Real.pi * Complex.I)
      (scaledPeriod period t (2 * Real.pi * Complex.I)) (t mark) p b c r (j r) (q r))
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in atTop,
      let τ := 2 * Real.pi * Complex.I
      let F := stageSystem k τ (scaledPeriod period t τ) (t mark) c (level b c) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let target := globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t mark)
        (pureCoordinates k (jetDirection (Fin n) ℂ ∘ targetLetter h))
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
      w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∀ (enum : Fin c ≃ (Fin k → Letter (Fin n))),
      GridTargets m D a (targetWord k h) target A enum := by
  filter_upwards [selectedFrequency h period t mark hb hs ha,
    (selected_scales hb hs).1.D_top.eventually (eventually_ge_atTop 1)] with r hf hD
  intro τ F P m D target w A B hw hBA hA hQ enum
  obtain ⟨u,hu⟩ := hf A B hw hBA hA hQ
  refine ⟨side_multiplier_pos (fun i => integral_side_norm_ge_one _ ?_)
    (by exact_mod_cast (show 1 ≤ D from hD)) (by positivity) (by norm_num),u,hu enum⟩
  intro he
  have hi : (B*A) i i = 1 := by rw [hBA, Matrix.one_apply_eq]
  have hzero (y) : A y i = 0 := by
    obtain ⟨j,rfl⟩ := enum.surjective y
    exact congrFun he j
  simp [Matrix.mul_apply,hzero] at hi

end Q484.Upper
