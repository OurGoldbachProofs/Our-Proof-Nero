import Q484.JointCrystal.PhysicalJet
import Q484.JointCrystal.Scale
import Q484.JointCrystal.Joint
import Q484.JointCrystal.JetDet
import Q484.JointCrystal.Receiving

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion MvPolynomial Filter
noncomputable section
variable {ι κ K H : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- The sampling point at infinity is fixed before the stopping index.
The trace is taken on the adjugate tensor, before the orbit correction. -/
def PhysicalComparison (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (s : Finset (Fin 5 → ℤ)) (a : MarkIndex ι κ ⊕ Fin 5 → ℕ), anchorValue p a ≠ 0 →
    ∃ D : ℕ, ∃ᶠ m : ℕ in atTop, ∃ N ≤ m^D, ∃ b : Node ι κ N,
      (∀ i, (b i).val = a i) ∧
      ∃ (W : Submodule ℂ (FrameTensor ι κ (2 * degreeBound p)))
        (c : Node ι κ N → Cross ι κ ℂ) (c₀ d : Cross ι κ K),
      Nonempty (Orbit H s U W (fun _ : Node ι κ N =>
        Real.exp (-(6*(m:ℝ)+3+((m^4:ℕ):ℝ))))) ∧
      Nonempty (Arithmetic W (frameForm (coeff p))
        (physicalJet (2 * degreeBound p) U c (gridValue p) b) m
        (receivingJet p mp B c₀ d b =
          Q484.Readout.pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))

theorem physical_levels (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hb : B.det = 1) (hu : U.det ≠ 0)
    (cmp : PhysicalComparison H mp B U) : HasLevels H mp B := by
  intro p s a ha
  obtain ⟨D,hm⟩ := cmp p s a ha
  obtain ⟨m,⟨N,hN,b,he,W,c,c₀,d,⟨o⟩,⟨T⟩⟩,hval,hanc⟩ :=
    (hm.and_eventually ((values_eventually p D).and
      (anchor_eventually p a ha U hu))).exists
  obtain ⟨op,vec,lower,anchor⟩ := hanc N b he
  have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le anchor)
  refine ⟨⟨N,b,he,m,U,W,m,6*(m:ℝ)+3+((m^4:ℕ):ℝ),by positivity,le_rfl,op,vec,
    hval N hN,lower,anchor,o,?_⟩⟩
  intro hz
  rw [receiving_read p mp B hb]
  exact arithmeticTrace p mp B U c c₀ d b hb hn W m T hz

end
end Q484.JointCrystal
