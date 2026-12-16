import Q484.MovingCompare.RoundRealized
import Q484.MovingCompare.VarSum

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {s d t : ℕ} {K G : Type} [Field K] [NumberField K]

theorem varRealized (f : G → K →ₐ[ℚ] ℂ) (bad : Finset G)
    (A ρ : ↥bad × Bool → ℕ) (I H S : ↥bad × Bool → Type)
    [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]
    (model : G → Entry s d → ℂ)
    (label : ∀ i, (Fin s → Fin 2) → ℕ → S i)
    (c : ∀ i, S i → Fin (A i) → Matrix (H i) (H i) ℂ)
    (P : ∀ i, S i → Matrix (RoundState (A i) (I i) (H i)) (Fin (ρ i)) ℂ)
    (Q : ∀ i, S i → Matrix (Fin (ρ i)) (RoundState (A i) (I i) (H i)) ℂ)
    (X : ∀ i, Matrix (EndIndex s d) (RoundState (A i) (I i) (H i)) ℂ)
    (Y : ∀ i, Matrix (RoundState (A i) (I i) (H i)) (EndIndex s d) ℂ)
    (a k b bits : ℕ) (M R prec D L amp r δ C err : ℝ)
    (N : ℝ) (hN : ∀ i, (Fintype.card (RoundState (A i) (I i) (H i)) : ℝ) ≤ N)
    (hk : (2 : ℝ)^L ≤ 2^k) (hak : k+1 ≤ a)
    (hm : 0 ≤ M) (hp : 0 ≤ prec) (ht : ∀ g ∈ bad, arrayNorm (model g) + 1 ≤ R)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ amp)
    (hc : ∀ i z j u v, ‖c i z j u v‖ ≤ 2^k)
    (hP : ∀ i z u j, ‖P i z u j‖ ≤ 2^k) (hQ : ∀ i z j v, ‖Q i z j v‖ ≤ 2^k)
    (hX : ∀ i j u, ‖X i j u‖ ≤ 2^k) (hY : ∀ i u j, ‖Y i u j‖ ≤ 2^k)
    (hF : ∀ i z u v, ‖(assignedBlocks (repeatedInput (I i) (c i z)) + P i z * Q i z) u v‖ ≤ 2^k)
    (hT : ∀ i, signedArrays model bad i =
      roundChain (fun w j => assignedBlocks (repeatedInput (I i) (c i (label i w j))) +
        P i (label i w j) * Q i (label i w j)) (X i) (Y i))
    (hr : 0 ≤ r)
    (hwidth : ∀ i, (Fintype.card (RoundState (A i) (I i) (H i)) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hM : ∀ i, (Fintype.card (RoundState (A i) (I i) (H i)) : ℝ) * (2^k+r) ≤ M)
    (hM' : 2^k+r ≤ M)
    (hd : 0 ≤ δ)
    (budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-prec))
    (hC : 0 ≤ C)
    (he : ∀ i, let ε := (1 : ℝ)/2^a; ε + ρ i * (ε * 2^k + (2^k + ε) * ε) ≤ r)
    (hcost : ∀ i, let W := 2*((a+k+1 : ℕ) : ℝ); W+W + ρ i * (W*W) ≤ C)
    (loss : (2 : ℝ) ^ (-prec + D + L + amp) + (Fintype.card (↥bad × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥bad × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          ((N * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) :
    ∃ (c' : ∀ i, S i → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
      (P' : ∀ i, S i → Matrix (RoundState (A i) (I i) (H i)) (Fin (ρ i)) GaussianInt[X])
      (Q' : ∀ i, S i → Matrix (Fin (ρ i)) (RoundState (A i) (I i) (H i)) GaussianInt[X])
      (B : ∀ i, Matrix (EndIndex s d) (RoundState (A i) (I i) (H i)) GaussianInt[X])
      (Y' : ∀ i, Matrix (RoundState (A i) (I i) (H i)) (EndIndex s d) GaussianInt[X])
      (q : K → ↥bad × Bool → GaussianInt[X]),
      let U := fun i z => assignedPolynomial (c' i z) (P' i z) (Q' i z)
      let p := fun ξ i => weightedChain (t := t) (q ξ i) (fun w j => U i (label i w j)) (B i) (Y' i)
      let shift := a+t*(a+s*(a+a)+a)
      (∀ ξ i, (q ξ i).natDegree ≤ 2*a) ∧
      (∀ i z, entryDegreeLE (U i z) (2*(a+a))) ∧
      (∀ i, entryDegreeLE (B i) (2*a)) ∧ (∀ i, entryDegreeLE (Y' i) (2*a)) ∧
      (∀ ξ j, (∑ i, p ξ i j).natDegree ≤ 2*shift) ∧
      ∀ ξ, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L) →
        Nonempty (VarFactors (signedArrays model bad) (signedWeights f bad ξ)
          t (fun j => ∑ i, p ξ i j) shift b L err) := by
  choose c' P' Q' hu using fun i z => roundAssigned (c i z) (P i z) (Q i z) a k (hc i z) (hP i z) (hQ i z)
  choose B hB using fun i => roundMatrixDigits (X i) a k (hX i)
  choose Y' hY' using fun i => roundMatrixDigits (Y i) a k (hY i)
  let U := fun i z => assignedPolynomial (c' i z) (P' i z) (Q' i z)
  let F := fun i z => assignedBlocks (repeatedInput (I i) (c i z)) + P i z * Q i z
  have dU (i z) : entryDegreeLE (U i z) (2*(a+a)) :=
    fun u v => ((hu i z).1 u v).trans (by omega)
  have dB (i) : entryDegreeLE (B i) (2*a) := fun u v => ((hB i).1 u v).trans (by omega)
  have dY (i) : entryDegreeLE (Y' i) (2*a) := fun u v => ((hY' i).1 u v).trans (by omega)
  have er (i : ↥bad × Bool) : (1 : ℝ)/2^a ≤ r := by
    have he := he i
    dsimp only at he
    exact (le_add_of_nonneg_right (by positivity)).trans he
  have mc (i : ↥bad × Bool) : 2*((a+k+1 : ℕ) : ℝ) ≤ C := by
    have hcost := hcost i
    dsimp only at hcost
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans hcost)
  have ea (i u v) := ((hB i).2.2 u v).trans (er i)
  have ey (i u v) := ((hY' i).2.2 u v).trans (er i)
  have eu (i z u v) := ((hu i z).2.2 u v).trans (he i)
  have ha (i j) : ‖roundLeft (X i) j‖ ≤ M :=
    (roundOperator (roundLeft (X i) j) (2^k) (by positivity)
      (fun _ v => hX i (j.1 2, j.2 1) v)).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) (Nat.cast_nonneg _)).trans (hM i))
  have hy (i j) : ‖roundRight ((Y' i).map (gaussianEval gaussianPlus a 2)) j‖ ≤ M :=
    (roundOperator_pair (roundRight (Y i) j) _ (2^k) r M (by positivity) hr
      (fun u _ => hY i u (j.1 1, j.2 0)) (fun u _ => ey i u (j.1 1, j.2 0))
      (by simpa using hM')).2.1
  have hs (i z) := roundOperator_pair (F i z) ((U i z).map (gaussianEval gaussianPlus (a+a) 2))
    (2^k) r M (by positivity) hr (hF i z) (eu i z) (hM i)
  obtain ⟨q,dq,dp,hrnd⟩ := varSignedFactors f bad
    (κ := fun i => RoundState (A i) (I i) (H i)) model (fun i w j => F i (label i w j))
    X Y (fun i w j => U i (label i w j)) B Y' a k a (a+a) a b bits M R prec D L amp r δ C err N hN
    hk hak hm hp ht hb hh hT hr hwidth hunit ha hy ea ey
    (fun i w j _ => hs i (label i w j)) hd budget hδ hC
    (fun i w j _ u v => ((hu i (label i w j)).2.1 u v).trans (hcost i))
    (fun i u v => ((hB i).2.1 u v).trans (mc i)) (fun i u v => ((hY' i).2.1 u v).trans (mc i))
    (fun i w j _ => dU i (label i w j)) dB dY loss
  exact ⟨c',P',Q',B,Y',q,dq,dU,dB,dY,dp,hrnd⟩

end
end Q484.MovingCompare
