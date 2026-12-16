import Q484.Readout.NodeTargetVector
import Q484.Criterion.SelectedJets

namespace Q484.Readout
open Q484.Stopping Q484.Main Q484.Smooth Q484.Criterion Matrix MvPolynomial
noncomputable section
variable {n d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (period : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ))

def nodeDirection (k : ℕ) (f : MvPolynomial (Fin n) ℚ) (a : Fin n → ℤ)
    (z : Fin n → ℂ) : (Fin k → Fin d) → ℂ :=
  (polyH k (pureCoordinates k) (jetMatrix z) (jetMatrix (fun i => (a i : ℂ)))
    (jetDirection (Fin n) ℂ) (aeval z f) (aeval (fun i => (a i : ℂ)) f)) ∘ targetWord k h

set_option maxHeartbeats 1200000 in
theorem nodeTargetEntry (z : Fin n → ℂ) (i j : Fin d) :
    shiftBasisMatrix h period t (t.symm z) i j =
      (periodDiagonal (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) *
        jetMatrix z) (targetLetter h j) (targetLetter h i) := by
  have hv := nodeTargetVector h period t z (Pi.single (targetLetter h i) 1) j
  have hx : (Pi.single (targetLetter h i) (1:ℂ)) ∘ targetLetter h = Pi.single i 1 := by
    funext r
    simp [Pi.single_apply]
  rw [hx] at hv
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv

theorem nodeGridTarget (k : ℕ) (f : MvPolynomial (Fin n) ℚ) (a : Fin n → ℤ)
    {L : ℕ} (x : Option (Fin n → Fin L)) (g : Fin k → Fin d) :
    globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t (t.symm (Q484.Criterion.gridPoint a x)))
      (nodeDirection h k f a (Q484.Criterion.gridPoint a x)) g =
      gridJet k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I))
        f a x (targetWord k h g) := by
  unfold globalFullTransform gridJet
  dsimp only
  let M := periodDiagonal (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) * jetMatrix (Q484.Criterion.gridPoint a x)
  let b := fun i => (a i : ℂ)
  let H := polyH k (pureCoordinates k) (jetMatrix (Q484.Criterion.gridPoint a x)) (jetMatrix b)
    (jetDirection (Fin n) ℂ) (aeval (Q484.Criterion.gridPoint a x) f) (aeval b f)
  change _ = ∑ r : Fin k → Letter (Fin n), (∏ i, M (targetWord k h g i) (r i)) * H r
  refine Fintype.sum_equiv (targetWord k h) _ _ ?_
  intro r
  exact congrArg (fun c => c * nodeDirection h k f a (Q484.Criterion.gridPoint a x) r)
    (Finset.prod_congr rfl fun i _ => nodeTargetEntry h period t (Q484.Criterion.gridPoint a x) (r i) (g i))


theorem nodeGridApprox (k : ℕ) (f : MvPolynomial (Fin n) ℚ) (a : Fin n → ℤ)
    {m D e w : ℕ} (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ)
    (ha : ∀ L : ℕ, L ≤ m^D → ∀ x : Option (Fin n → Fin L), ∃ u : Fin w → ℂ,
      ‖gridJet k (2*Real.pi*Complex.I) (scaledPeriod period t (2*Real.pi*Complex.I)) f a x -
        (fun g => ∑ j, (A g j : ℂ) * u j)‖ ≤ ((2:ℝ)^(m^4))⁻¹ ∧
        ∀ j, ‖u j‖ ≤ (m:ℝ)^e)
    (L : ℕ) (hL : L ≤ m^D) (x : Option (Fin n → Fin L)) :
    ∃ u : Fin w → ℂ, (∀ j, ‖u j‖ ≤ (m:ℝ)^e) ∧
      ∀ g, ‖globalFullTransform (fun _ : Fin k => shiftBasisMatrix h period t (t.symm (Q484.Criterion.gridPoint a x)))
        (nodeDirection h k f a (Q484.Criterion.gridPoint a x)) g -
        ∑ j, (A (targetWord k h g) j : ℂ) * u j‖ ≤ ((2:ℝ)^(m^4))⁻¹ := by
  obtain ⟨u,hu,hsize⟩ := ha L hL x
  refine ⟨u,hsize,fun g => ?_⟩
  rw [nodeGridTarget]
  exact (norm_le_pi_norm _ (targetWord k h g)).trans hu

end
end Q484.Readout


