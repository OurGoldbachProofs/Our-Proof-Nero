import Q484.MovingCompare.RoundAssigned
import Q484.MovingCompare.RoundSum
import Q484.MovingCompare.RoundWave

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

abbrev RoundState (A : ℕ) (I H : Type) := Fin A × (I × H)
variable {s d t A ρ : ℕ} {I H K G S : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H] [Field K] [NumberField K]

/-- The label map may repeat a station arbitrarily. Every occurrence uses
the same polynomial factors, even for different words. -/
theorem roundRealized (f : G → K →ₐ[ℚ] ℂ) (bad : Finset G)
    (model : G → Entry s d → ℂ)
    (label : ↥bad × Bool → (Fin s → Fin 2) → ℕ → S)
    (c : S → Fin A → Matrix H H ℂ)
    (P : S → Matrix (RoundState A I H) (Fin ρ) ℂ)
    (Q : S → Matrix (Fin ρ) (RoundState A I H) ℂ)
    (X : ↥bad × Bool → Matrix (EndIndex s d) (RoundState A I H) ℂ)
    (Y : ↥bad × Bool → Matrix (RoundState A I H) (EndIndex s d) ℂ)
    (a k b bits : ℕ) (M R prec D L amp r δ C err : ℝ)
    (hk : (2 : ℝ)^L ≤ 2^k) (hak : k+1 ≤ a)
    (hm : 0 ≤ M) (hp : 0 ≤ prec) (ht : ∀ g ∈ bad, arrayNorm (model g) + 1 ≤ R)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp)
    (hc : ∀ z i u v, ‖c z i u v‖ ≤ 2^k)
    (hP : ∀ z u i, ‖P z u i‖ ≤ 2^k) (hQ : ∀ z i v, ‖Q z i v‖ ≤ 2^k)
    (hX : ∀ i j u, ‖X i j u‖ ≤ 2^k) (hY : ∀ i u j, ‖Y i u j‖ ≤ 2^k)
    (hF : ∀ z u v, ‖(assignedBlocks (repeatedInput I (c z)) + P z * Q z) u v‖ ≤ 2^k)
    (hT : ∀ i, signedArrays model bad i =
      roundChain (fun w j => assignedBlocks (repeatedInput I (c (label i w j))) +
        P (label i w j) * Q (label i w j)) (X i) (Y i))
    (hr : 0 ≤ r)
    (hwidth : (Fintype.card (RoundState A I H) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hM : (Fintype.card (RoundState A I H) : ℝ) * (2^k+r) ≤ M)
    (hM' : 2^k+r ≤ M)
    (hd : 0 ≤ δ)
    (budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec))
    (hC : 0 ≤ C)
    (he : let ε := (1 : ℝ)/2^a
          ε + ρ * (ε * 2^k + (2^k + ε) * ε) ≤ r)
    (hcost : let W := 2*((a+k+1 : ℕ) : ℝ)
             W+W + ρ * (W*W) ≤ C)
    (loss : (2 : ℝ) ^ (-prec + D + L + amp) + (Fintype.card (↥bad × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥bad × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          (((Fintype.card (RoundState A I H) : ℝ) * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) :
    ∃ (c' : S → Fin A → Matrix H H GaussianInt[X])
      (P' : S → Matrix (RoundState A I H) (Fin ρ) GaussianInt[X])
      (Q' : S → Matrix (Fin ρ) (RoundState A I H) GaussianInt[X])
      (B : ↥bad × Bool → Matrix (EndIndex s d) (RoundState A I H) GaussianInt[X])
      (Y' : ↥bad × Bool → Matrix (RoundState A I H) (EndIndex s d) GaussianInt[X])
      (q : K → ↥bad × Bool → GaussianInt[X]),
      let U := fun z => assignedPolynomial (c' z) (P' z) (Q' z)
      let N := a+t*(a+s*(a+a)+a)
      ∃ (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*a)
        (dU : ∀ z, entryDegreeLE (U z) (2*(a+a)))
        (dB : ∀ i, entryDegreeLE (B i) (2*a)) (dY : ∀ i, entryDegreeLE (Y' i) (2*a)),
      let wave := roundWave t a label U B Y' q dq dU dB dY
      (∀ ξ j, (∑ i, wave.poly ξ i j).natDegree ≤ 2*N) ∧
      ∀ ξ, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L) →
        Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
          t (fun j => ∑ i, wave.poly ξ i j) N b L err) := by
  choose c' P' Q' hu using fun z => roundAssigned (c z) (P z) (Q z) a k (hc z) (hP z) (hQ z)
  choose B hB using fun i => roundMatrixDigits (X i) a k (hX i)
  choose Y' hY' using fun i => roundMatrixDigits (Y i) a k (hY i)
  let U := fun z => assignedPolynomial (c' z) (P' z) (Q' z)
  let F := fun z => assignedBlocks (repeatedInput I (c z)) + P z * Q z
  have dU (z) : entryDegreeLE (U z) (2*(a+a)) :=
    fun u v => ((hu z).1 u v).trans (by omega)
  have dB (i) : entryDegreeLE (B i) (2*a) := fun u v => ((hB i).1 u v).trans (by omega)
  have dY (i) : entryDegreeLE (Y' i) (2*a) := fun u v => ((hY' i).1 u v).trans (by omega)
  have er : (1 : ℝ)/2^a ≤ r := by
    dsimp only at he
    exact (le_add_of_nonneg_right (by positivity)).trans he
  have mc : 2*((a+k+1 : ℕ) : ℝ) ≤ C := by
    dsimp only at hcost
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hcost)
  have ea (i u v) := ((hB i).2.2 u v).trans er
  have ey (i u v) := ((hY' i).2.2 u v).trans er
  have eu (z u v) := ((hu z).2.2 u v).trans he
  have ha (i j) : ‖roundLeft (X i) j‖ ≤ M :=
    (roundOperator (roundLeft (X i) j) (2^k) (by positivity)
      (fun _ v => hX i (j.1 2, j.2 1) v)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (Nat.cast_nonneg _)).trans hM)
  have hy (i j) : ‖roundRight ((Y' i).map (gaussianEval gaussianPlus a 2)) j‖ ≤ M :=
    (roundOperator_pair (roundRight (Y i) j) _ (2^k) r M (by positivity) hr
      (fun u _ => hY i u (j.1 1, j.2 0)) (fun u _ => ey i u (j.1 1, j.2 0))
      (by simpa using hM')).2.1
  have hs (z) := roundOperator_pair (F z) ((U z).map (gaussianEval gaussianPlus (a+a) 2))
    (2^k) r M (by positivity) hr (hF z) (eu z) hM
  obtain ⟨q,dq,dp,hrnd⟩ := signedFactors f bad model (fun i w j => F (label i w j))
    X Y (fun i w j => U (label i w j)) B Y' a k a (a+a) a b bits M R prec D L amp r δ C err
    hk hak hm hp ht hb hh hT hr hwidth hunit ha hy ea ey
    (fun i w j _ => hs (label i w j)) hd budget hδ hC
    (fun i w j _ u v => ((hu (label i w j)).2.1 u v).trans hcost)
    (fun i u v => ((hB i).2.1 u v).trans mc) (fun i u v => ((hY' i).2.1 u v).trans mc)
    (fun i w j _ => dU (label i w j)) dB dY loss
  exact ⟨c',P',Q',B,Y',q,dq,dU,dB,dY,dp,hrnd⟩

end
end Q484.MovingCompare
