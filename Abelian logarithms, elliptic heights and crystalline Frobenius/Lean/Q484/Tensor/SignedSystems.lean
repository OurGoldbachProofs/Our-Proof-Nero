import Q484.Tensor.PhysicalSystems
import Q484.Tensor.SignedPhysical

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Q484.Smooth Polynomial
open scoped Matrix.Norms.Operator Classical

set_option maxHeartbeats 7500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

theorem signed_systems {W K Γ : Type} [Field K] [NumberField K] [DecidableEq Γ]
    {s d : ℕ} (f : Γ → K →ₐ[ℚ] ℂ) (model : Γ → Entry s d → ℂ) (bad : Finset Γ)
    {A ρ : ↥bad → ℕ} {I H : ↥bad → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]
    (G : W → OrdinarySystem (ChainSites s)) (scale : ℝ) (cost : ℕ → ℝ)
    (c : (i : ↥bad) → Fin s × Bool → Fin (A i) → Matrix (H i) (H i) ℂ)
    (P : (i : ↥bad) → Fin s × Bool → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) ℂ)
    (Q : (i : ↥bad) → Fin s × Bool → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) ℂ)
    (L : (i : ↥bad) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) ℂ)
    (R : (i : ↥bad) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) ℂ)
    (t N b k cut bits : ℕ) (M B prec D E lossExp err a δ : ℝ)
    (sys : ∀ i : ↥bad, ∀ ω, PhysicalSystem s d t (A i) (ρ i) (I i) (H i) (G ω) scale cost)
    (hc : ∀ i j u x y, ‖c i j u x y‖ ≤ 2^k)
    (hP : ∀ i j x y, ‖P i j x y‖ ≤ 2^k) (hQ : ∀ i j x y, ‖Q i j x y‖ ≤ 2^k)
    (hL : ∀ i x y, ‖L i x y‖ ≤ 2^k) (hR : ∀ i x y, ‖R i x y‖ ≤ 2^k)
    (hmodel : ∀ i : ↥bad, model i.val = orbitSlice
      (fun u => assignedBlocks (repeatedInput (I i) (c i u)) + P i u * Q i u)
      (fun w => word (reversedBits s w)) (L i) (R i))
    (hk : lossExp ≤ k)
    (hN : t*(b+s*(b+b)+b)+b ≤ N)
    (hdeg : N+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ 2*N)
    (hm : 0 ≤ M) (hp : 0 ≤ prec)
    (hb : (Fintype.card (↥bad × Bool) : ℝ) ≤ (2 : ℝ)^D) (hh : (t : ℝ)*B^(t-1) ≤ (2 : ℝ)^E)
    (ha : ∀ i, (Fintype.card (Fin (A i) × (I i × H i)) : ℝ)*((2:ℝ)^k+1/2^b) ≤ M)
    (hy : (2:ℝ)^k+1/2^b ≤ M)
    (hs : ∀ i, (Fintype.card (Fin (A i) × (I i × H i)) : ℝ) *
        (2^k + ρ i * ((2:ℝ)^k * 2^k) + assignedDigitError (ρ i) b k) ≤ M)
    (hr : 0 ≤ a) (he : 1/(2:ℝ)^b ≤ a) (hstep : ∀ i, assignedDigitError (ρ i) b k ≤ a)
    (hw : (Fintype.card (AssignedWidth (fun j : ↥bad × Bool => A j.1) (fun j => I j.1) (fun j => H j.1)) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)))
    (hu : a ≤ (2 : ℝ)^(-(bits : ℝ))) (hd : 0 ≤ δ)
    (hbudget : ((s : ℝ)+2)*M^(s+1)*(2 : ℝ)^(-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2 : ℝ)^(-prec)) :
    let mass := assignedMassBound (fun j : ↥bad × Bool => A j.1) (fun j => I j.1)
      (fun j => H j.1) (fun j => ρ j.1) s t (fun _ => b) (fun _ => k)
      (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ))
    (∀ i : ↥bad, arrayNorm (model i.val) + 1 ≤ B) →
    (2 : ℝ)^(-prec+D+lossExp+E) + (Fintype.card (↥bad × Bool) : ℝ)*(1/2^b)*B^t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ)*mass^2/(2^(cut+1))^2) ≤ err →
    ∀ ξ : K, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2:ℝ)^lossExp) →
    ∃ p : (↥bad × Bool) → ChainEntries s d t → Polynomial GaussianInt,
      (∀ j, (∑ i, p i j).natDegree ≤ 2*N) ∧
      (∀ i ω, Nonempty (AssignedData (systemValue G d t ω) scale cost (p i))) ∧
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ) t
        (fun j => ∑ i, p i j) N cut lossExp err) := by
  intro mass ht loss ξ hξ
  have h := physical_systems (Ω := ↥bad × Bool) (A := fun i => A i.1)
    (I := fun i => I i.1) (H := fun i => H i.1) (ρ := fun i => ρ i.1)
    G scale cost (fun i u a => signedMatrix i.2 (c i.1 u a))
    (fun i u => signedMatrix i.2 (P i.1 u)) (fun i u => signedMatrix i.2 (Q i.1 u))
    (fun i => signedMatrix i.2 (L i.1)) (fun i => signedMatrix i.2 (R i.1))
    t N b k cut bits M B prec D E lossExp err a δ (fun i => sys i.1)
    (fun i j u x y => (signedMatrix_norm _ _ _ _).le.trans (hc i.1 j u x y))
    (fun i j x y => (signedMatrix_norm _ _ _ _).le.trans (hP i.1 j x y))
    (fun i j x y => (signedMatrix_norm _ _ _ _).le.trans (hQ i.1 j x y))
    (fun i x y => (signedMatrix_norm _ _ _ _).le.trans (hL i.1 x y))
    (fun i x y => (signedMatrix_norm _ _ _ _).le.trans (hR i.1 x y))
    hN hdeg hm hp hb hh (fun i => ha i.1) hy (fun i => hs i.1) hr he
      (fun i => hstep i.1) hw hu hd hbudget hδ
  have eq := fun i : ↥bad × Bool =>
    signedPhysicalAt model bad i (c i.1) (P i.1) (Q i.1) (L i.1) (R i.1) (hmodel i.1)
  have ht' (i : ↥bad × Bool) : arrayNorm (signedArrays model bad i) + 1 ≤ B := by
    unfold signedArrays
    split
    · exact ht i.1
    · simpa [arrayNorm, arraySq] using ht i.1
  rw [show signedArrays model bad = _ from funext eq]
  refine h (fun i => (congrArg (fun v => arrayNorm v + 1) (eq i).symm).le.trans (ht' i))
    loss _ (fun i => (signedWeights_bound f bad ξ _ hξ i).trans ?_)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hk

end Q484.Tensor
