import Q484.JointCrystal.PhysicalJet
import Q484.JointCrystal.JetDet
import Q484.JointCrystal.Arithmetic

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion MvPolynomial Q484.Readout
noncomputable section
variable {ι κ K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] {N : ℕ}

def receivingJet (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (c d : Cross ι κ K) (a : Node ι κ N) :=
  let A := fiveShears (fun i => ((a (.inr i)).val : K))
  let n := fun i => ((a (.inl i)).val : K)
  polyH (2 * degreeBound p) (pureCoordinates (2 * degreeBound p)) (jetMatrix B mp c)
    (jetMatrix A n d) (jetDirection ι κ K)
    (aeval (markedEntries mp B) p) (aeval (markedEntries n A) p)

theorem receiving_at_zero (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (c d : Cross ι κ K) (a : Node ι κ N) (hb : B.det = 1)
    (hp : aeval (markedEntries mp B) p = 0) :
    receivingJet p mp B c d a =
      pureCoordinates (2 * degreeBound p) (jetDirection ι κ K) := by
  unfold receivingJet
  exact polyH_true _ _ _ _ _ _ _ (jetMatrix_det B mp c hb) hp

def arithmeticTrace (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (c : Node ι κ N → Cross ι κ ℂ)
    (c₀ d : Cross ι κ K) (a : Node ι κ N) (hb : B.det = 1)
    (ha : gridValue p a ≠ 0) (W : Submodule ℂ (FrameTensor ι κ (2 * degreeBound p)))
    (m : ℕ) (input : Arithmetic W (frameForm (coeff p))
      (physicalJet (2 * degreeBound p) U c (gridValue p) a) m
      (receivingJet p mp B c₀ d a =
        pureCoordinates (2 * degreeBound p) (jetDirection ι κ K)))
    (hp : aeval (markedEntries mp B) p = 0) :
    TraceData (aeval (markedEntries mp B) p) W (frameForm (coeff p))
      (fun _ => 1) (gridValue p) (gridVector (2 * degreeBound p) U) a
      ((2:ℝ)^(m^4))⁻¹ := by
  have hd (i : Node ι κ N) : (atJet c i).det = 1 :=
    jetMatrix_det _ _ _ (fiveShears_det _)
  have h0 : physicalJet (2 * degreeBound p) U c (gridValue p) a a = 0 := by
    rw [physicalJet_eq _ _ _ _ a a (hd a)]
    simp [transformedSample, div_self ha]
  exact transportPhysical ha hd (input.trace (gridValue p) a h0 _
    (receiving_at_zero p mp B c₀ d a hb) hp)

end
end Q484.JointCrystal
