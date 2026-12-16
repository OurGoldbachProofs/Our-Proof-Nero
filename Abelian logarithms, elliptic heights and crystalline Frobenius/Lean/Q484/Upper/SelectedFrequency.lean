import Q484.Stopping.SelectedSide
import Q484.Upper.FrequencyPackage
import Q484.Stopping.SelectedPhysicalTarget
import Q484.Stopping.TargetTolerance
import Q484.Scales.Paper

namespace Q484.Upper
open Q484.Main Q484.Readout Q484.Smooth Q484.Scales Q484.Compression Q484.Stopping Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem selectedFrequency {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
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
      let ε := (2:ℝ)^(-(m:ℝ)^4)/3
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
      w ≤ c → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      let A₀ := A.submatrix (targetWord k h) id
      ∃ u : Fin w → ℂ, ∀ (enum : Fin c ≃ (Fin k → Letter (Fin n))),
        let q₀ := sideMultiplier (fun j => ‖fun t => A (enum t) j‖) D (2*a*k) (1/2)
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
            ∑ i, ‖(A₀ g i : ℂ)‖ ≤ (2:ℝ)^(-4*precision a m D) := by
  have scale := (selected_scales hb hs).1
  filter_upwards [selected_side hb hs a, selected_physical_target h period t mark hb hs a,
    scale.m_top.eventually (frequencyPackage k (c+1)), target_tolerance scale ha 0 le_rfl]
    with r side coeff size tol
  intro τ F P m D target ε w A B hw hBA hA hQ A₀
  obtain ⟨u,hu,ht⟩ := coeff A B hw hBA hA hQ
  obtain ⟨hA',hsides⟩ := side A hA
  refine ⟨u,?_⟩
  intro enum q₀ N _ _ hN G _ _ S T hi d₀ a₁ σ _ _ full
  obtain ⟨hq,htile⟩ := hsides enum
  have hp : m ≤ m^(c+1) := Nat.le_self_pow (by omega) _
  have hbound (g : Fin k → Fin d) (i : Fin w) : ‖(A₀ g i : ℂ)‖ ≤ 2^(m^2) :=
    hA' (targetWord k h g) i
  exact size hN (hw.trans (Nat.le_succ _)) q₀ a₁ ((htile S T hi).trans hp)
    (fun i => (hq i).trans hp) full A₀ u target _ hbound hu tol.2.2.2 ht

end Q484.Upper
