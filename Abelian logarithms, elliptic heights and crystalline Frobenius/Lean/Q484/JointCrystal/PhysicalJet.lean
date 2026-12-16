import Q484.JointCrystal.Selection
import Q484.JointCrystal.JetSample

namespace Q484.JointCrystal
open Q484.Crystal Q484.Criterion MvPolynomial
noncomputable section
variable {ι κ K : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)]
  [Field K] [CharZero K] {N : ℕ}

def atJet (c : Node ι κ N → Cross ι κ ℂ) (i : Node ι κ N) :=
  jetMatrix (fiveShears (shearAt i)) (markAt i) (c i)

def physicalJet (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : Node ι κ N → Cross ι κ ℂ) (f : Node ι κ N → ℂ)
    (a i : Node ι κ N) : FrameTensor ι κ k :=
  tensorCLM k (periodMatrix U * atJet c i)
    (polyH k (tensorPower k) (atJet c i) (atJet c a) (jetDirection ι κ ℂ) (f i) (f a))

theorem physicalJet_eq (k : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (c : Node ι κ N → Cross ι κ ℂ) (f : Node ι κ N → ℂ) (a i : Node ι κ N)
    (h : (atJet c i).det = 1) :
    physicalJet k U c f a i =
      transformedSample (fun _ => 1) f (gridVector k U) a i := by
  have he := jet_sample_transport k U (fiveShears (shearAt i)) (fiveShears (shearAt a))
    (markAt i) (markAt a) (c i) (c a) (f i) (f a)
  unfold atJet at h
  rw [h, one_pow] at he
  exact he

def transportPhysical {k : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {c : Node ι κ N → Cross ι κ ℂ} {f : Node ι κ N → ℂ} {a : Node ι κ N}
    {fp : K} {W : Submodule ℂ (FrameTensor ι κ k)} {Φ : FrameTensor ι κ k →L[ℂ] ℂ}
    {δ : ℝ} (ha : f a ≠ 0) (h : ∀ i, (atJet c i).det = 1)
    (T : TraceData fp W Φ (fun _ => 1) f (physicalJet k U c f a) a δ) :
    TraceData fp W Φ (fun _ => 1) f (gridVector k U) a δ := by
  refine T.transport _ _ _ _ id ?_
  intro i
  have h0 : physicalJet k U c f a a = 0 := by
    rw [physicalJet_eq k U c f a a (h a)]
    simp [transformedSample, div_self ha]
  rw [transformedSample, h0, smul_zero, sub_zero, one_smul]
  exact physicalJet_eq k U c f a i (h i)

theorem receiving_read (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → K) (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1) :
    Q484.Readout.rationalFunctional K (coeff p)
      (Q484.Readout.pureCoordinates _ (rawFrame 1 B mp)) = aeval (markedEntries mp B) p := by
  have h := Classical.choose_spec (frame_functional p (degreeBound p) (Nat.le_succ _))
    K 1 B mp hb
  rw [Matrix.det_one, one_pow, one_mul] at h
  exact h

end
end Q484.JointCrystal
