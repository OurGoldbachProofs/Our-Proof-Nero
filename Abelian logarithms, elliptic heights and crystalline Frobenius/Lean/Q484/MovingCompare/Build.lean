import Q484.MovingCompare.Node
import Q484.MovingCompare.Grid
import Q484.Upper.Weighted
import Q484.Upper.WeightedDegree
import Q484.Upper.WeightCard

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Smooth Q484.Quant Q484.Readout
open Real NumberField Finset Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def badSet {K F : Type} [Field K] [Field F] [Algebra F K] [Fintype (K ≃ₐ[F] K)]
    (event : (K ≃ₐ[F] K) → Prop) :=
  univ.filter (fun g : K ≃ₐ[F] K => g ≠ 1 ∧ event g)

structure Wave {K J : Type} [Fintype J] (s d t L : ℕ) (K' : K → J → GaussianInt[X]) where
  C : J → Type
  H : J → Type
  [fc : ∀ v, Fintype (C v)]
  [fh : ∀ v, Fintype (H v)]
  [dc : ∀ v, DecidableEq (C v)]
  [dh : ∀ v, DecidableEq (H v)]
  M : K → ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) GaussianInt[X]
  A : K → ∀ v, Matrix (EndIndex s d) (C v × H v) GaussianInt[X]
  B : K → ∀ v, Matrix (C v × H v) (EndIndex s d) GaussianInt[X]
  n : J → ℕ
  l : J → ℕ
  m : J → ℕ
  r : J → ℕ
  hq : ∀ ξ v, (K' ξ v).natDegree ≤ n v
  hM : ∀ ξ v w i, i < s → entryDegreeLE (M ξ v w i) (m v)
  hL : ∀ ξ v, entryDegreeLE (A ξ v) (l v)
  hR : ∀ ξ v, entryDegreeLE (B ξ v) (r v)
  degree : ∀ v, n v + t * (l v + s*m v + r v) ≤ 2*L

attribute [instance] Wave.fc Wave.fh Wave.dc Wave.dh

variable {K J : Type} [Fintype J] {s d t L : ℕ} {wt : K → J → GaussianInt[X]}

def Wave.poly (z : Wave s d t L wt) (ξ : K) (v : J) (y : ChainEntries s d t) :=
  weightedChain (wt ξ v) (z.M ξ v) (z.A ξ v) (z.B ξ v) y

def Wave.factor (z : Wave s d t L wt) (ξ : K) (v : J) (j : Fin (2*L+1)) (k : Bool)
    (r : Fin t × (Fin s ⊕ Bool)) :=
  let ev := fun a => gaussianEval (if k then gaussianPlus else gaussianMinus) a (laurentNodes L j)
  chainFactor (fun w i => (z.M ξ v w i).map (ev (z.m v)))
    ((z.B ξ v).map (ev (z.r v))) ((z.A ξ v).map (ev (z.l v))) r.2

structure Plane (z : Wave s d t L wt) (U : ℝ) where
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
  assigned : ∀ ξ v ω, Nonempty (AssignedData (φ ω) a (edgeExpense s x U C H) (z.poly ξ v))
  scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V
  ideal : Nonempty (IdealEdges φ a U x)
  size :
    let w := planeValue φ a (identityPower s d t)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    0 ≤ w + A ∧ w + A ≤ U^102

end
end Q484.MovingCompare


