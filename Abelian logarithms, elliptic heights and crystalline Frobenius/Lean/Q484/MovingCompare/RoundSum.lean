import Q484.MovingCompare.RoundBound
import Q484.MovingCompare.RoundSigned

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial Finset
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
variable {s d t : ℕ} {κ K G : Type} [Fintype κ] [DecidableEq κ] [Field K] [NumberField K]

/-- Choose the scalar digits on all trace multipliers at once. Outside the
admissible set we use zero, so the interpolation degree is unconditional. -/
theorem signedDigits (f : G → K →ₐ[ℚ] ℂ) (bad : Finset G)
    (a k : ℕ) (L : ℝ) (hk : (2 : ℝ)^L ≤ 2^k) :
    ∃ q : K → ↥bad × Bool → GaussianInt[X],
      (∀ ξ u, (q ξ u).natDegree ≤ a+k+1) ∧
      (∀ ξ u, gaussianMass (q ξ u) ≤ 2*((a+k+1 : ℕ) : ℝ)) ∧
      ∀ ξ, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L) →
        ∀ u, ‖signedWeights f bad ξ u - gaussianEval gaussianPlus a 2 (q ξ u)‖ ≤ 1/2^a := by
  let z := fun ξ u => if ∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L then signedWeights f bad ξ u else 0
  have hz (ξ : K) (u : ↥bad × Bool) : ‖z ξ u‖ ≤ 2^k := by
    unfold z
    split
    · next h => exact (signedWeights_bound f bad ξ _ h u).trans hk
    · simp
  choose q h using fun ξ => roundDigits (z ξ) a k (hz ξ)
  refine ⟨q, fun ξ => (h ξ).1, fun ξ => (h ξ).2.1, ?_⟩
  intro ξ hξ u
  simpa only [z, if_pos hξ] using (h ξ).2.2 u

theorem signedFactors (f : G → K →ₐ[ℚ] ℂ) (bad : Finset G)
    (model : G → Entry s d → ℂ)
    (F : ↥bad × Bool → (Fin s → Fin 2) → ℕ → Matrix κ κ ℂ)
    (A : ↥bad × Bool → Matrix (EndIndex s d) κ ℂ)
    (X : ↥bad × Bool → Matrix κ (EndIndex s d) ℂ)
    (U : ↥bad × Bool → (Fin s → Fin 2) → ℕ → Matrix κ κ GaussianInt[X])
    (B : ↥bad × Bool → Matrix (EndIndex s d) κ GaussianInt[X])
    (Y : ↥bad × Bool → Matrix κ (EndIndex s d) GaussianInt[X])
    (a k l m n b bits : ℕ) (M R P D L H r δ C err : ℝ)
    (hk : (2 : ℝ)^L ≤ 2^k) (hak : k+1 ≤ a)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (ht : ∀ g ∈ bad, arrayNorm (model g) + 1 ≤ R)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i, signedArrays model bad i = roundChain (F i) (A i) (X i))
    (hr : 0 ≤ r) (hwidth : (Fintype.card κ : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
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
          (((Fintype.card κ : ℝ) * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) :
    ∃ q : K → ↥bad × Bool → GaussianInt[X],
      let p := fun ξ i => weightedChain (t := t) (q ξ i) (U i) (B i) (Y i)
      let N := a+t*(l+s*m+n)
      (∀ ξ i, (q ξ i).natDegree ≤ 2*a) ∧
      (∀ ξ j, (∑ i, p ξ i j).natDegree ≤ 2*N) ∧
      ∀ ξ, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ)^L) →
        Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
          t (fun j => ∑ i, p ξ i j) N b L err) := by
  obtain ⟨q,dq,mq,eq⟩ := signedDigits f bad a k L hk
  refine ⟨q, ?_⟩
  intro p N
  refine ⟨fun ξ i => (dq ξ i).trans (by omega), ?_⟩
  constructor
  · intro ξ j
    refine (weightedChain_sum_degree (q ξ) U B Y (2*a) (2*l) (2*m) (2*n)
      (fun i => (dq ξ i).trans (by omega)) du db dy j).trans ?_
    unfold N
    exact le_of_eq (by ring)
  · intro ξ hξ
    have ht' (i : ↥bad × Bool) : arrayNorm (signedArrays model bad i) + 1 ≤ R := by
      rw [signed_roundNorm]
      exact ht i.1.val i.1.property
    exact roundFactors (signedArrays model bad) (signedWeights f bad ξ) F A X (q ξ) U B Y
      a l m n b bits M R P D L H r δ (1/2^a) C (2*((a+k+1 : ℕ) : ℝ)) err
      hm hp ht' hb hh hT hr hwidth hunit ha hy he hx hs hd budget hδ (eq ξ hξ)
      hC (mq ξ) hG hB hY loss

end
end Q484.MovingCompare
