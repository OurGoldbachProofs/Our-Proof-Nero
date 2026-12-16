import Q484.Tensor.AssignedChain
import Q484.Upper.WeightedDegree

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Polynomial

variable {K J : Type} [Fintype J] {s d : ℕ} {A ρ : J → ℕ}
    {I H : J → Type} [∀ v, Fintype (I v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (I v)] [∀ v, DecidableEq (H v)]
    (t N b k B : ℕ)
    (c : K → ∀ v : J, Fin s → Fin 2 → Fin (A v) → Matrix (H v) (H v) GaussianInt[X])
    (P : K → ∀ v : J, Fin s → Fin 2 →
      Matrix (Fin (A v) × (I v × H v)) (Fin (ρ v)) GaussianInt[X])
    (Q : K → ∀ v : J, Fin s → Fin 2 →
      Matrix (Fin (ρ v)) (Fin (A v) × (I v × H v)) GaussianInt[X])
    (q : K → J → GaussianInt[X])
    (L : K → ∀ v : J, Matrix (EndIndex s d) (Fin (A v) × (I v × H v)) GaussianInt[X])
    (R : K → ∀ v : J, Matrix (Fin (A v) × (I v × H v)) (EndIndex s d) GaussianInt[X])

/-- The degrees in assignedScalarAny, assignedDigits and assignedEndpoints
give the degree of the whole sum, even with varying block sizes and ranks. -/
theorem assignedDegree
    (hq : ∀ ξ v, (q ξ v).natDegree ≤ N+k+1)
    (hM : ∀ ξ v w i, i < s →
      entryDegreeLE (assignedStation (c ξ v) (P ξ v) (Q ξ v) w i) ((b+k+1)+(b+k+1)))
    (hL : ∀ ξ v, entryDegreeLE (L ξ v) (b+k+1))
    (hR : ∀ ξ v, entryDegreeLE (R ξ v) (b+k+1))
    (hbudget : N+k+1+t*((b+k+1)+s*((b+k+1)+(b+k+1))+(b+k+1)) ≤ 2*B) :
    ∀ ξ (j : ChainEntries s d t), (∑ v,
      assignedChain (c ξ v) (P ξ v) (Q ξ v) (q ξ v) (L ξ v) (R ξ v) j).natDegree ≤ 2*B :=
  weightedDegree (C := fun v => Fin (A v)) (H := fun v => I v × H v) t B q
    (fun ξ v => assignedStation (c ξ v) (P ξ v) (Q ξ v)) L R
    (fun _ => N+k+1) (fun _ => b+k+1) (fun _ => (b+k+1)+(b+k+1))
    (fun _ => b+k+1) hq hM hL hR (fun _ => hbudget)

end Q484.Tensor
