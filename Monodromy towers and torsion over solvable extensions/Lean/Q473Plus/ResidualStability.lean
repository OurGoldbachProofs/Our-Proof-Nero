import Q473Plus.ActualStability
import Q473Plus.Exact.ConstituentSolvable
namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact UniformBombieriLang.UniformPoints.PointBounds
variable {g d : ℕ}

theorem actual_residual_stability (hg : 0 < g) (hd : 0 < d)
    (jacobian : FixedRelativeJacobian) (serre : SerreHyperplaneHilbert)
    (goel : GoelTheorem) (analytic : GeometricUniformisation)
    (semisimple : GroundSemisimplicity) (lattices : OrderLatticeFiniteness)
    (poincare : PoincareDecomposition) (quotients : FiniteEtaleQuotients)
    (faltings : TateSemisimplicity) (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (i : Member g d) :
    (∃ n, ∀ k ≥ n, layers i.variety k = layers i.variety n) ↔
      ∀ p : ℕ, ∀ [Fact p.Prime], ∀ W,
        ∀ h : simpleUnder (rationalAction (actualImage analytic p i)) ⊤ W,
          ¬ Group.IsSolvable (residualImage (actualImage analytic p i) W h.2.1) := by
  rw [actual_core_stability hg hd jacobian serre goel analytic semisimple lattices
    poincare quotients faltings refs i]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  letI := compact_actual analytic p i
  rw [core_simple]
  exact forall_congr' fun W => forall_congr' fun h =>
    not_congr (constituent_solvable (actualImage analytic p i) W h.2.1)
end Q473Plus
