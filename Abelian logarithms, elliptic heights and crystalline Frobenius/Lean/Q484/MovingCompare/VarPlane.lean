import Q484.MovingCompare.SystemPlane
import Q484.MovingCompare.RoundRealized

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

variable {s d : ℕ} {K J : Type} [Fintype J]
    {A ρ : J → ℕ} {I H S : J → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (H i)]

def varWave (t m : ℕ) (label : ∀ i, (Fin s → Fin 2) → ℕ → S i)
    (U : ∀ i, S i → Matrix (RoundState (A i) (I i) (H i)) (RoundState (A i) (I i) (H i)) GaussianInt[X])
    (B : ∀ i, Matrix (EndIndex s d) (RoundState (A i) (I i) (H i)) GaussianInt[X])
    (Y : ∀ i, Matrix (RoundState (A i) (I i) (H i)) (EndIndex s d) GaussianInt[X])
    (q : K → J → GaussianInt[X])
    (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*m)
    (dU : ∀ i z, entryDegreeLE (U i z) (2*(m+m)))
    (dB : ∀ i, entryDegreeLE (B i) (2*m)) (dY : ∀ i, entryDegreeLE (Y i) (2*m)) :
    Wave s d t (m+t*(m+s*(m+m)+m)) q where
  C := fun i => Fin (A i)
  H := fun i => I i × H i
  M := fun _ i w j => U i (label i w j)
  A := fun _ => B
  B := fun _ => Y
  n := fun _ => 2*m
  l := fun _ => 2*m
  m := fun _ => 2*(m+m)
  r := fun _ => 2*m
  hq := dq
  hM := fun _ i w j _ => dU i (label i w j)
  hL := fun _ => dB
  hR := fun _ => dY
  degree := fun _ => le_of_eq (by ring)

def varPlane {U C D : ℝ} (t m : ℕ)
    (plane : NodePlane J s d t (m+t*(m+s*(m+m)+m)) U C D)
    (hs : 0 < s) (hu : 8 ≤ U) (hsU : (s : ℝ) ≤ U)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdim : C + D ≤ (s : ℝ) + log d / log 2 + (U^100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * D)
    (assigned : ∀ i ω, AssignedSystem (plane.φ ω) plane.a
      (edgeExpense s (stationAbscissa s U) U C D) (I i) (H i) (A i) (ρ i))
    (label : ∀ i, (Fin s → Fin 2) → ℕ → S i)
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val)
    (c : ∀ i, S i → Fin (A i) → Matrix (H i) (H i) GaussianInt[X])
    (P : ∀ i, S i → Matrix (RoundState (A i) (I i) (H i)) (Fin (ρ i)) GaussianInt[X])
    (Q : ∀ i, S i → Matrix (Fin (ρ i)) (RoundState (A i) (I i) (H i)) GaussianInt[X])
    (B : ∀ i, Matrix (EndIndex s d) (RoundState (A i) (I i) (H i)) GaussianInt[X])
    (Y : ∀ i, Matrix (RoundState (A i) (I i) (H i)) (EndIndex s d) GaussianInt[X])
    (q : K → J → GaussianInt[X])
    (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*m)
    (dU : ∀ i z, entryDegreeLE (assignedPolynomial (c i z) (P i z) (Q i z)) (2*(m+m)))
    (dB : ∀ i, entryDegreeLE (B i) (2*m)) (dY : ∀ i, entryDegreeLE (Y i) (2*m)) :
    Plane (varWave t m label (fun i z => assignedPolynomial (c i z) (P i z) (Q i z))
      B Y q dq dU dB dY) U := by
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs hu hsU
  refine @Plane.mk K J _ s d t _ q _ U plane.Ω plane.instΩ plane.diam plane.a
    plane.ha plane.haU plane.φ plane.ψ plane.unitφ plane.mono plane.restrict plane.unit
    plane.add plane.atg (stationAbscissa s U) C D hsU h0 hend hx hmono hdim hgap
    (edgeExpense_nonneg hC hD hend hmono) ?_ plane.scalar plane.ideal plane.size
  intro ξ i ω
  exact (assigned i ω).data m (fun _ : Unit => label i) (fun _ => bit i)
    (c i) (P i) (Q i) (fun _ => B i) (fun _ => Y i) (fun ξ _ => q ξ i)
    (fun ξ _ => dq ξ i) (dU i) (fun _ => dB i) (fun _ => dY i) ξ ()

end
end Q484.MovingCompare
