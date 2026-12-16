import Q484.MovingCompare.VarBound
import Q484.MovingCompare.RoundSum

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial Finset
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
variable {s d t : ℕ} {K G : Type} [Field K] [NumberField K]

theorem varSignedFactors (f : G → K →ₐ[ℚ] ℂ) (bad : Finset G)
    {κ : ↥bad × Bool → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (model : G → Entry s d → ℂ)
    (F : ∀ i : ↥bad × Bool, (Fin s → Fin 2) → ℕ → Matrix (κ i) (κ i) ℂ)
    (A : ∀ i : ↥bad × Bool, Matrix (EndIndex s d) (κ i) ℂ)
    (X : ∀ i : ↥bad × Bool, Matrix (κ i) (EndIndex s d) ℂ)
    (U : ∀ i : ↥bad × Bool, (Fin s → Fin 2) → ℕ → Matrix (κ i) (κ i) GaussianInt[X])
    (B : ∀ i : ↥bad × Bool, Matrix (EndIndex s d) (κ i) GaussianInt[X])
    (Y : ∀ i : ↥bad × Bool, Matrix (κ i) (EndIndex s d) GaussianInt[X])
    (a k l m n b bits : ℕ) (M R P D L H r δ C err : ℝ)
    (N : ℝ) (hN : ∀ i, (Fintype.card (κ i) : ℝ) ≤ N)
    (hk : (2 : ℝ)^L ≤ 2^k) (hak : k+1 ≤ a)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (ht : ∀ g ∈ bad, arrayNorm (model g) + 1 ≤ R)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i, signedArrays model bad i = roundChain (F i) (A i) (X i))
    (hr : 0 ≤ r) (hwidth : ∀ i, (Fintype.card (κ i) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (ha : ∀ i j, ‖roundLeft (A i) j‖ ≤ M)
    (hy : ∀ i j, ‖roundRight ((Y i).map (gaussianEval gaussianPlus n 2)) j‖ ≤ M)
    (he : ∀ i j v, ‖A i j v - gaussianEval gaussianPlus l 2 (B i j v)‖ ≤ r)
    (hx : ∀ i j v, ‖X i j v - gaussianEval gaussianPlus n 2 (Y i j v)‖ ≤ r)
    (hs : ∀ i w j, j < s → ‖F i w j‖ ≤ M ∧
      ‖(U i w j).map (gaussianEval gaussianPlus m 2)‖ ≤ M ∧
      ∀ u v, ‖F i w j u v - gaussianEval gaussianPlus m 2 (U i w j u v)‖ ≤ r)
    (hd : 0 ≤ δ)
    (budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-P))
    (hC : 0 ≤ C)
    (hG : ∀ i w j, j < s → ∀ u v, gaussianMass (U i w j u v) ≤ C)
    (hB : ∀ i u v, gaussianMass (B i u v) ≤ C)
    (hY : ∀ i u v, gaussianMass (Y i u v) ≤ C)
    (du : ∀ i w j, j < s → entryDegreeLE (U i w j) (2*m))
    (db : ∀ i, entryDegreeLE (B i) (2*l)) (dy : ∀ i, entryDegreeLE (Y i) (2*n))
    (loss : (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card (↥bad × Bool) : ℝ) * (1/2^a) * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card (↥bad × Bool) : ℝ) * ((2*((a+k+1 : ℕ) : ℝ)) *
          ((N * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) :
    ∃ q : K → ↥bad × Bool → GaussianInt[X],
      let p := fun ξ i => weightedChain (t := t) (q ξ i) (U i) (B i) (Y i)
      let N := a+t*(l+s*m+n)
      (∀ ξ i, (q ξ i).natDegree ≤ 2*a) ∧
      (∀ ξ j, (∑ i, p ξ i j).natDegree ≤ 2*N) ∧
      ∀ ξ, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L) →
        Nonempty (VarFactors (signedArrays model bad) (signedWeights f bad ξ)
          t (fun j => ∑ i, p ξ i j) N b L err) := by
  obtain ⟨q,dq,mq,eq⟩ := signedDigits f bad a k L hk
  refine ⟨q, ?_⟩
  intro p shift
  refine ⟨fun ξ i => (dq ξ i).trans (by omega), ?_⟩
  constructor
  · intro ξ j
    have hterm (i : ↥bad × Bool) : (p ξ i j).natDegree ≤ 2*shift := by
      refine (weightedChain_degree (q ξ i) (U i) (B i) (Y i)
        (2*l) (2*m) (2*n) (du i) (db i) (dy i) j).trans ?_
      refine (Nat.add_le_add_right ((dq ξ i).trans (show a+k+1 ≤ 2*a by omega)) _).trans ?_
      unfold shift
      exact le_of_eq (by ring)
    suffices ∀ S : Finset (↥bad × Bool), (∑ i ∈ S, p ξ i j).natDegree ≤ 2*shift from
      this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (natDegree_add_le _ _).trans (max_le (hterm i) ih)
  · intro ξ hξ
    have ht' (i : ↥bad × Bool) : arrayNorm (signedArrays model bad i) + 1 ≤ R := by
      rw [signed_roundNorm]
      exact ht i.1.val i.1.property
    exact varFactors (signedArrays model bad) (signedWeights f bad ξ) F A X (q ξ) U B Y
      a l m n b bits M R P D L H r δ (1/2^a) C (2*((a+k+1 : ℕ) : ℝ)) err N hN
      hm hp ht' hb hh hT hr hwidth hunit ha hy he hx hs hd budget hδ (eq ξ hξ)
      hC (mq ξ) hG hB hY loss

end
end Q484.MovingCompare

