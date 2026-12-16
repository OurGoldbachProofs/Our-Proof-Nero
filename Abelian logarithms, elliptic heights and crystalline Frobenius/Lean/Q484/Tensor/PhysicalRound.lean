import Q484.Tensor.PhysicalGauge
import Q484.Tensor.AssignedNorm
import Q484.Tensor.AssignedMass
import Q484.Tensor.AssignedDegree
import Q484.Tensor.AssignedScalar
import Q484.Tensor.AssignedEndpoints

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

/-- Choose the polynomial stations and endpoints before seeing the weights.
Every permitted weight array is then represented with the same matrices. -/
theorem physical_round
    (c : (i : Ω) → Fin s × Bool → Fin (A i) → Matrix (H i) (H i) ℂ)
    (P : (i : Ω) → Fin s × Bool → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) ℂ)
    (Q : (i : Ω) → Fin s × Bool → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) ℂ)
    (L : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) ℂ)
    (R : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) ℂ)
    (t N b k cut bits : ℕ) (M B prec D E lossExp err a δ : ℝ)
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
    ∃ (c' : (i : Ω) → Fin s → Fin 2 → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
      (P' : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (A i) × (I i × H i)) (Fin (ρ i)) GaussianInt[X])
      (Q' : (i : Ω) → Fin s → Fin 2 → Matrix (Fin (ρ i)) (Fin (A i) × (I i × H i)) GaussianInt[X])
      (L' : (i : Ω) → Matrix (EndIndex s d) (Fin (A i) × (I i × H i)) GaussianInt[X])
      (R' : (i : Ω) → Matrix (Fin (A i) × (I i × H i)) (EndIndex s d) GaussianInt[X]),
      ∀ weight : Ω → ℂ, (∀ i, ‖weight i‖ ≤ 2^k) →
      ∃ q : Ω → GaussianInt[X],
        let p := fun j : ChainEntries s d t => ∑ i,
          assignedChain (c' i) (P' i) (Q' i) (q i) (L' i) (R' i) j
        (∀ i, weight i = 0 → q i = 0) ∧ (∀ j, (p j).natDegree ≤ 2*N) ∧
          Nonempty (RoundedFactors T weight t p N cut lossExp err) := by
  intro T mass ht loss
  choose c' P' Q' hS using fun i =>
    assignedDigits (physicalBits (c i)) (physicalBits (P i)) (physicalBits (Q i)) b k
      (fun _ _ => hc i _) (fun _ _ => hP i _) (fun _ _ => hQ i _)
  choose L' R' dl dr ml mr ep using fun i => assignedEndpoints (L i) (R i) b k (hL i) (hR i)
  refine ⟨c',P',Q',L',R',?_⟩
  intro weight hweight
  obtain ⟨q,hq,dq,mq,hzero⟩ := assignedScalars weight (fun _ => b) (fun _ => b+b)
    (fun _ => b) s t N b k hweight (fun _ => hN)
  refine ⟨q,hzero,?_,?_⟩
  · exact assignedDegree t N b k N (fun _ : Unit => c') (fun _ => P') (fun _ => Q')
      (fun _ => q) (fun _ => L') (fun _ => R')
      (fun _ i => (dq i).trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.sub_le _ _) _) _))
      (fun _ i w n hn => (hS i w n hn).2.2.2.1) (fun _ => dl) (fun _ => dr) hdeg ()
  let U := fun i (j : Entry s d) => assignedComplex (physicalBits (c i))
    (physicalBits (P i)) (physicalBits (Q i)) (j.1 0)
  have norm := assignedNorm c' P' Q' L' R' (fun _ => b) (fun _ => b+b) (fun _ => b)
    bits T (fun i => assignedLeft (L i)) (fun i => assignedRight (R i)) U M B prec a δ
    hm hp ht (fun i => physical_gauge (c i) (P i) (Q i) (L i) (R i))
    (fun i j => (ep i j).1.trans (ha i)) hr hw hu
    (fun i j x y => ((ep i j).2.2.1 x y).trans he)
    (fun i j n hn => ⟨(hS i (j.1 0) n hn).1.trans (hs i), (hS i (j.1 0) n hn).2.1.trans (hs i),
      fun x y => ((hS i (j.1 0) n hn).2.2.1 x y).trans (hstep i)⟩)
    (fun i j => (ep i j).2.1.trans hy)
    (fun i j x y => ((ep i j).2.2.2 x y).trans he) hd hbudget hδ
  exact ⟨assignedFactorsWide c' P' Q' L' R' q (fun _ => b) (fun _ => b+b) (fun _ => b)
    N cut bits T weight (fun i => assignedLeft (L i)) (fun i => assignedRight (R i)) U
    M B prec D E lossExp err a δ (1/2^b) mass hm hp ht hb hh
    (fun i => physical_gauge (c i) (P i) (Q i) (L i) (R i))
    (fun i j => (ep i j).1.trans (ha i)) hr hw hu
    (fun i j x y => ((ep i j).2.2.1 x y).trans he)
    (fun i j n hn => ⟨(hS i (j.1 0) n hn).1.trans (hs i), (hS i (j.1 0) n hn).2.1.trans (hs i),
      fun x y => ((hS i (j.1 0) n hn).2.2.1 x y).trans (hstep i)⟩)
    (fun i j => (ep i j).2.1.trans hy)
    (fun i j x y => ((ep i j).2.2.2 x y).trans he) hd hbudget hδ hq norm
    (assignedMass c' P' Q' L' R' q (fun _ => b) (fun _ => k) _
      (fun i w n hn => (hS i w n hn).2.2.2.2) ml mr mq) loss⟩

end Q484.Tensor
