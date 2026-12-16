import Q484.Readout.NodeGridTarget
import Q484.Readout.NodeDirectionSize
import Q484.Readout.NodeGridNumerics

namespace Q484.Readout
open Q484.Criterion Q484.Main Q484.Smooth Q484.Stopping Q484.Scales Filter
variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

theorem nodeDirectionBound (k : ℕ) (f : MvPolynomial (Fin n) ℚ) (a : Fin n → ℤ) (D : ℕ) :
    ∃ e : ℕ, ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^D → ∀ x : Option (Fin n → Fin L),
      ∀ g, ‖nodeDirection h k f a (Q484.Criterion.gridPoint a x) g‖ ≤ (m:ℝ)^e := by
  obtain ⟨e,he⟩ := nodeDirectionSize k f a D
  exact ⟨e,he.mono fun m hm L hL x g => (norm_le_pi_norm _ (targetWord k h g)).trans (hm L hL x)⟩

theorem nodeGridResolve {seq deg : ℕ → ℕ} (scale : PaperScale seq deg) {α : ℝ} (hα : 0 < α)
    (k : ℕ) (f : MvPolynomial (Fin n) ℚ) (a : Fin n → ℤ) (D e : ℕ) :
    ∀ᶠ r in atTop, let m := seq r
    ∀ {w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ),
    (∀ L : ℕ, L ≤ m^D → ∀ x : Option (Fin n → Fin L), ∃ u : Fin w → ℂ,
      ‖gridJet k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) f a x -
        (fun g => ∑ j, (A g j : ℂ) * u j)‖ ≤ ((2:ℝ)^(m^4))⁻¹ ∧
        ∀ j, ‖u j‖ ≤ (m:ℝ)^e) →
    ∀ L : ℕ, L ≤ m^D → ∀ x : Option (Fin n → Fin L),
    ∃ u : Fin w → ℂ, (∀ j, ‖u j‖ ≤ (2:ℝ)^(m^2)) ∧
      ∀ g, ‖globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t (t.symm (Q484.Criterion.gridPoint a x)))
        (nodeDirection h k f a (Q484.Criterion.gridPoint a x)) g -
        ∑ j, (A (targetWord k h g) j : ℂ) * u j‖ ≤ (2:ℝ)^(-4*precision α m (deg r))/2 := by
  filter_upwards [nodeGridNumerics scale hα e] with r hr
  intro m w A ha L hL x
  obtain ⟨u,hu,hg⟩ := nodeGridApprox h period t k f a A ha L hL x
  exact ⟨u, fun j => (hu j).trans hr.1, fun g => (hg g).trans hr.2⟩

end Q484.Readout

