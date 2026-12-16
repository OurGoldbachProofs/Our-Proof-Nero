import Q484.JointCrystal.CurveBoxBasis

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.Smooth
noncomputable section
set_option maxHeartbeats 2500000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

theorem curveBoxJetNorm (i : Col I (PairIndex I)) :
    ‖jetDirection I (PairIndex I) ℂ i‖ ≤ 1 := by
  cases i <;> simp [jetDirection, Matrix.one_apply] <;> split <;> simp

theorem curveBoxTarget (h : Fin d ≃ Col I (PairIndex I)) (k : ℕ)
    {b δ H : ℝ} (hb : ∀ i, ‖rawFrame U B m i‖ ≤ b) (hH : b^k + δ ≤ H)
    (g : Fin k → Fin d) :
    ‖globalFullTransform (fun _ : Fin k => curveBoxBasis h U B m c)
      (Q484.Readout.pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)) g‖ + δ ≤ H := by
  rw [curveBoxBasis_transform, Q484.Readout.pureCoordinates, norm_prod]
  apply le_trans _ hH
  refine add_le_add ?_ le_rfl
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun a _ => norm_nonneg (rawFrame U B m (h (g a))))
    (fun a _ => hb (h (g a))))

private theorem curveBoxFiniteBound {α : Type} [Finite α] (f : α → ℂ) :
    ∃ b : ℝ, ∀ a, ‖f a‖ ≤ b := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun a => ‖f a‖)).bddAbove
  exact ⟨b,fun a => hb ⟨a,rfl⟩⟩

theorem curveBoxNorm (hU : U.det ≠ 0) (hB : B.det ≠ 0) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ {d : ℕ} (h : Fin d ≃ Col I (PairIndex I))
      (D : Matrix (Fin d) (Fin d) ℂ), D * curveBoxBasis h U B m c = 1 →
      (∀ i j, ‖curveBoxBasis h U B m c i j‖ ≤ b) ∧
      (∀ i j, ‖D i j‖ ≤ b) ∧
      ∀ (k : ℕ) (g : Fin k → Fin d),
        ‖globalFullTransform (fun _ : Fin k => curveBoxBasis h U B m c)
          (Q484.Readout.pureCoordinates k (jetDirection I (PairIndex I) ℂ ∘ h)) g‖ ≤ b^k := by
  classical
  let n := Fintype.card (Col I (PairIndex I))
  let entry := fun w : (Fin n ≃ Col I (PairIndex I)) × Fin n × Fin n =>
    curveBoxBasis w.1 U B m c w.2.1 w.2.2
  let dual := fun w : (Fin n ≃ Col I (PairIndex I)) × Fin n × Fin n =>
    (curveBoxBasis w.1 U B m c)⁻¹ w.2.1 w.2.2
  obtain ⟨a,ha⟩ := curveBoxFiniteBound entry
  obtain ⟨b,hb⟩ := curveBoxFiniteBound dual
  obtain ⟨r,hr⟩ := curveBoxFiniteBound (rawFrame U B m)
  let R := max (max 1 r) (max a b)
  refine ⟨R,le_trans (le_max_left _ _) (le_max_left _ _),?_⟩
  intro d h D hD
  have hd : d = n := by simpa [n] using Fintype.card_congr h
  subst d
  have inv : D = (curveBoxBasis h U B m c)⁻¹ := by
    calc
      D = D * (curveBoxBasis h U B m c * (curveBoxBasis h U B m c)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (curveBoxBasis_unit h U B m c hU hB), mul_one]
      _ = _ := by rw [← mul_assoc,hD,one_mul]
  refine ⟨fun i j => (ha (h,i,j)).trans ((le_max_left a b).trans (le_max_right _ _)),?_,?_⟩
  · rw [inv]
    exact fun i j => (hb (h,i,j)).trans ((le_max_right a b).trans (le_max_right _ _))
  · intro k g
    have bound : ∀ i, ‖rawFrame U B m i‖ ≤ R :=
      fun i => (hr i).trans ((le_max_right 1 r).trans (le_max_left _ _))
    simpa using curveBoxTarget U B m c h k (δ := 0) (H := R^k) bound (by simp) g

end
end Q484.JointCrystal
