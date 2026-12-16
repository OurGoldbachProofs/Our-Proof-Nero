import Q484.MovingCompare.RoundAssignData
namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
structure PlaneSystem (J I B : Type) [Fintype J] [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] (s d t L A ρ : ℕ) (U : ℝ) where
  Ω : Type
  [instΩ : Nonempty Ω]
  diam : ℝ
  a : ℝ
  ha : 0 < a
  haU : a ≤ U^2
  φ : Ω → SiteTensor s d t → ℝ
  ψ : Ω → (((i : ChainSites s) → ((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) → ℂ) → ℝ
  unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ
  mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V
  restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V
  unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1
  add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j)
  atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a
  x : ℕ → ℝ
  C : ℝ
  H : ℝ
  hs : (s : ℝ) ≤ U
  h0 : x 0 = 0
  hend : x s = 1 / 2
  hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2
  hmono : ∀ i < s, x i ≤ x (i+1)
  hdim : C + H ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹
  hgap : 1 ≤ (s : ℝ) - 2 * H
  hcost₀ : 0 ≤ (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s x U C H i.val)
  assigned : ∀ ω, AssignedSystem (φ ω) a (edgeExpense s x U C H) I B A ρ
  scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V
  ideal : Nonempty (IdealEdges φ a U x)
  size :
    let w := planeValue φ a (identityPower s d t)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U^102

variable {s d t A ρ : ℕ} {I H S J K : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] [Fintype J]

def PlaneSystem.realize {U : ℝ} (m : ℕ)
    (sys : PlaneSystem J I H s d t (m+t*(m+s*(m+m)+m)) A ρ U)
    (label : J → (Fin s → Fin 2) → ℕ → S)
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val)
    (c : S → Fin A → Matrix H H GaussianInt[X])
    (P : S → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : S → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (B : J → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (Y : J → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (q : K → J → GaussianInt[X])
    (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*m)
    (dU : ∀ z, entryDegreeLE (assignedPolynomial (c z) (P z) (Q z)) (2*(m+m)))
    (dB : ∀ i, entryDegreeLE (B i) (2*m)) (dY : ∀ i, entryDegreeLE (Y i) (2*m)) :
    Plane (roundWave t m label (fun z => assignedPolynomial (c z) (P z) (Q z))
        B Y q dq dU dB dY) U :=
  @Plane.mk K J _ s d t _ q _ U sys.Ω sys.instΩ sys.diam sys.a sys.ha sys.haU sys.φ sys.ψ
    sys.unitφ sys.mono sys.restrict sys.unit sys.add sys.atg sys.x sys.C sys.H sys.hs
    sys.h0 sys.hend sys.hx sys.hmono sys.hdim sys.hgap sys.hcost₀
    (fun ξ i ω => (sys.assigned ω).data m label bit c P Q B Y q dq dU dB dY ξ i)
    sys.scalar sys.ideal sys.size

end
end Q484.MovingCompare

