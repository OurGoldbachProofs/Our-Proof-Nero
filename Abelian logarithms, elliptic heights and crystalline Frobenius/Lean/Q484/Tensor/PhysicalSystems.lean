import Q484.Tensor.PhysicalRound
import Q484.Tensor.PhysicalSystem
import Q484.Spectral.SystemBounds

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Q484.Smooth Polynomial
open scoped Matrix.Norms.Operator

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
  {s d : ℕ} {A ρ : Ω → ℕ} {I H : Ω → Type}
  [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]

set_option maxHeartbeats 6500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096


theorem physical_systems {W : Type}
    (G : W → OrdinarySystem (ChainSites s)) (scale : ℝ) (cost : ℕ → ℝ)
    (c : (i : Ω) → Fin s × Bool → Fin (A i) → Matrix (H i) (H i) ℂ)
    (P : (i : Ω) → Fin s × Bool → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) ℂ)
    (Q : (i : Ω) → Fin s × Bool → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) ℂ)
    (L : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) ℂ)
    (R : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) ℂ)
    (t N b k cut bits : ℕ) (M B prec D E lossExp err a δ : ℝ)
    (sys : ∀ i : Ω, ∀ ω, PhysicalSystem s d t (A i) (ρ i) (I i) (H i) (G ω) scale cost)
    (hc : ∀ i j u x y, ‖c i j u x y‖ ≤ 2^k)
    (hP : ∀ i j x y, ‖P i j x y‖ ≤ 2^k) (hQ : ∀ i j x y, ‖Q i j x y‖ ≤ 2^k)
    (hL : ∀ i x y, ‖L i x y‖ ≤ 2^k) (hR : ∀ i x y, ‖R i x y‖ ≤ 2^k)
    (hN : t*(b+s*(b+b)+b)+b ≤ N)
    (hdeg : N+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ 2*N)
    (hm : 0 ≤ M) (hp : 0 ≤ prec)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ)^D) (hh : (t : ℝ)*B^(t-1) ≤ (2 : ℝ)^E)
    (ha : ∀ i, (Fintype.card (Fin (A i) × (I i × H i)) : ℝ)*((2:ℝ)^k+1/2^b) ≤ M)
    (hy : (2:ℝ)^k+1/2^b ≤ M)
    (hs : ∀ i, (Fintype.card (Fin (A i) × (I i × H i)) : ℝ) *
        (2^k + ρ i * ((2:ℝ)^k * 2^k) + assignedDigitError (ρ i) b k) ≤ M)
    (hr : 0 ≤ a) (he : 1/(2:ℝ)^b ≤ a) (hstep : ∀ i, assignedDigitError (ρ i) b k ≤ a)
    (hw : (Fintype.card (AssignedWidth A I H) : ℝ)*a ≤ (2 : ℝ)^(-(bits : ℝ)))
    (hu : a ≤ (2 : ℝ)^(-(bits : ℝ))) (hd : 0 ≤ δ)
    (hbudget : ((s : ℝ)+2)*M^(s+1)*(2 : ℝ)^(-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2 : ℝ)^(-prec)) :
    let T := fun i => orbitSlice (fun u => assignedBlocks (repeatedInput (I i) (c i u)) + P i u * Q i u)
      (fun w => word (reversedBits s w)) (L i) (R i)
    let mass := assignedMassBound A I H ρ s t (fun _ => b) (fun _ => k)
      (fun _ => 2*((N-t*(b+s*(b+b)+b)+k+1 : ℕ) : ℝ))
    (∀ i, arrayNorm (T i) + 1 ≤ B) →
    (2 : ℝ)^(-prec+D+lossExp+E) + (Fintype.card Ω : ℝ)*(1/2^b)*B^t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ)*mass^2/(2^(cut+1))^2) ≤ err →
    ∀ weight : Ω → ℂ, (∀ i, ‖weight i‖ ≤ 2^k) →
    ∃ p : Ω → ChainEntries s d t → Polynomial GaussianInt,
      (∀ j, (∑ i, p i j).natDegree ≤ 2*N) ∧
      (∀ i ω, Nonempty (AssignedData (systemValue G d t ω) scale cost (p i))) ∧
      Nonempty (RoundedFactors T weight t (fun j => ∑ i, p i j) N cut lossExp err) := by
  intro T mass ht loss weight hweight
  obtain ⟨c',P',Q',L',R',hw'⟩ := physical_round c P Q L R t N b k cut bits M B prec D E
    lossExp err a δ hc hP hQ hL hR hN hdeg hm hp hb hh ha hy hs hr he hstep hw hu hd
    hbudget hδ ht loss
  obtain ⟨q,_,hd',hf⟩ := hw' weight hweight
  exact ⟨fun i => assignedChain (c' i) (P' i) (Q' i) (q i) (L' i) (R' i), hd',
    fun i ω => ⟨(sys i ω).assign (c' i) (P' i) (Q' i) (q i) (L' i) (R' i)⟩,hf⟩

end Q484.Tensor
