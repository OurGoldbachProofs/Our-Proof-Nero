import Q484.JointCrystal.CurveStableData
import Q484.JointCrystal.CurveStableSelected
import Q484.JointCrystal.CurveDenseStage

namespace Q484.JointCrystal
open Q484.Crystal Q484.Stopping Q484.Height Q484.Upper Q484.Criterion
open Q484.General Q484.Scales Filter
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {k : ℕ}
local notation "Wrd" => FrameWord I (PairIndex I)

structure CurveNodeModels (e₀ : ℤ) (e : Wrd k) (x : Wrd k → ℂ)
    (initial : Set (Wrd k → ℤ)) (k₀ b d : ℕ) (j q : ℕ → ℕ) (P : ℕ → Finset ℕ) where
  [primes : ∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
  a : ℝ
  ha : 1 / (b : ℝ) ≤ a
  K : Type
  [fieldK : Field K]
  [nfK : NumberField K]
  L : ℕ → Type
  [fieldL : ∀ r, Field (L r)]
  [nfL : ∀ r, NumberField (L r)]
  [alg : ∀ r, Algebra K (L r)]
  [tower : ∀ r, IsScalarTower ℚ K (L r)]
  [dim : ∀ r, FiniteDimensional K (L r)]
  [gal : ∀ r, IsGalois K (L r)]
  [fin : ∀ r, Fintype (L r ≃ₐ[K] L r)]
  B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (Wrd k → ZMod l.val)
  [maps : ∀ r, ∀ l : ↥(P r), Fintype (B r l →ₗ[ZMod l.val] reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r)))]
  h : ∀ r, ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val
    (stageSystem x initial d (level b d) (cutoff b) r (j r))) (B r l)
  ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →* CoordinateAut (Wrd k) l.val
  models :
    let F := fun r => stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (Q484.Main.sampledIndex (F r) (P r) (q r))^k₀
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut (Wrd k) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (ActualColumnImage I k e₀ (P r) hdv σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))

end Q484.JointCrystal


