import Q484.Main.SelectedReadout
import Q484.Readout.MarkedPeriod
import Q484.Mixed.ComplexTorus

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.Main
open Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping MvPolynomial Matrix

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    {A : AbelianVariety K} {Idx : Type} [Fintype Idx] [DecidableEq Idx] [Nonempty Idx]
    {V : Type} [AddCommGroup V] [Module ℂ V]

set_option maxHeartbeats 1400000

theorem period_selection (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω ℂ]
    [IsScalarTower K Ω ℂ] (E : VectorExtension A) (R : E.points)
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (basis : Module.Basis Idx ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (Idx → ℂ)) (f : MvPolynomial Idx ℚ) (hf : f ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let k := Fintype.card Idx * power
    let d := Fintype.card (Fin k → Letter Idx)
    let b := 100 * d * k
    ∃ (e : (Idx → ℂ) ≃ₗ[ℂ] V) (u : V)
      (a : Idx → ℤ) (c : (Fin k → Letter Idx) → ℚ) (j q : ℕ → ℕ),
      let U := scaledPeriod e t τ
      let v := t u
      2 ≤ k ∧ 0 < b ∧ τ ≠ 0 ∧
      (∀ z : Idx → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      exp u = towerPoints K Ω ℂ E.total (restrictPoints E.total (fieldPointArrow K Ω) R) ∧
      IsUnit U.det ∧ (∀ i, e (Pi.single i 1) = (basis i : V)) ∧
      periodComparison (periodMatrix e t) v (τ, -(U *ᵥ v), U) =
        (τ, 0, τ • (1 : Matrix Idx Idx ℂ)) ∧
      aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = U.det ^ power * aeval x f) ∧
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r) := by
  intro τ power k d b
  have hτ : τ ≠ 0 := Q484.Mixed.complexTorusPeriod_ne
  have hpw : 2 ≤ power := le_max_left _ _
  have hk : 2 ≤ k := hpw.trans (Nat.le_mul_of_pos_left power Fintype.card_pos)
  have hd : 0 < d := Fintype.card_pos
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)
  obtain ⟨e,u,ker,hu,hU,he,_,_,hread⟩ :=
    marked_period Ω E R exp onto basis comparison inclusion t hτ
  obtain ⟨a,c,j,q,ha,hc,hN,hD,hs,_⟩ :=
    selected_readout hτ (scaledPeriod e t τ) hU.ne_zero (t u) f hf 0 hp hb hpw
      (le_max_right _ _)
  exact ⟨e,u,a,c,j,q,hk,hb,hτ,ker,hu,hU,he,hread,ha,hc,hN,hD,hs⟩

end Q484.Main

