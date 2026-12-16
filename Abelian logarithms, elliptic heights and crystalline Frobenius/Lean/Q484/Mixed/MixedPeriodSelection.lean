import Q484.Mixed.BlockComparison
import Q484.Mixed.BlockMarked
import Q484.Mixed.Nonzero
import Q484.Main.PeriodSelection

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct
namespace Q484.Mixed
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping MvPolynomial Matrix

set_option maxHeartbeats 1800000

theorem mixed_period_selection {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {I T : Type} [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] [Nonempty (I ⊕ T)]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω ℂ]
    [IsScalarTower K Ω ℂ] (E : VectorExtension A) (R : E.points × Additive (T → Kˣ))
    (exp : V →+ fieldRows E.total ℂ) (onto : Function.Surjective exp)
    (basis : Module.Basis I ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V))
    (t : V ≃ₗ[ℂ] (I → ℂ)) (f : MvPolynomial (I ⊕ T) ℚ) (hf : f ≠ 0)
    {p : ℕ} (hp : p.Prime) :
    let τ := (2 : ℂ) * Real.pi * Complex.I
    let power := max 2 f.totalDegree
    let k := Fintype.card (I ⊕ T) * power
    let d := Fintype.card (Fin k → Letter (I ⊕ T))
    let b := 100 * d * k
    ∃ (e : (I → ℂ) ≃ₗ[ℂ] V) (u : V) (w : T → ℂ)
      (a : I ⊕ T → ℤ) (c : (Fin k → Letter (I ⊕ T)) → ℚ) (j q : ℕ → ℕ),
      let U := τ • period (T := T) (periodMatrix e t)⁻¹ τ⁻¹
      let v := Sum.elim (t u) w
      2 ≤ k ∧ 0 < b ∧ τ ≠ 0 ∧
      (∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ n : ℤ, z i = n) ∧
      (∀ i, e (Pi.single i 1) = (basis i : V)) ∧
      complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
        (Sum.elim (e.symm u) (complexTorusFrame.symm w)) =
        vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R) ∧
      IsUnit U.det ∧
      periodComparison (period (periodMatrix e t) τ) v (τ, -(U *ᵥ v), U) =
        (τ, 0, τ • (1 : Matrix (I ⊕ T) (I ⊕ T) ℂ)) ∧
      aeval (fun i => (a i : ℂ)) f ≠ 0 ∧
      (∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = U.det ^ power * aeval x f) ∧
      Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => degree b r (j r)) atTop atTop ∧
      ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r) := by
  intro τ power k d b
  have hτ : τ ≠ 0 := complexTorusPeriod_ne
  have hpw : 2 ≤ power := le_max_left _ _
  have hk : 2 ≤ k := hpw.trans (Nat.le_mul_of_pos_left power Fintype.card_pos)
  have hd : 0 < d := Fintype.card_pos
  have hb : 0 < b := Nat.mul_pos (Nat.mul_pos (by decide) hd) (by omega)
  obtain ⟨e,u,ker,hu,_,he,hdet,_,_⟩ :=
    marked_period Ω E R.1 exp onto basis comparison inclusion t hτ
  obtain ⟨w,_,hm⟩ := mixed_exp_marked Ω E T R exp e u hu
  have hinv := Matrix.mul_nonsing_inv _ hdet
  have hU := mixed_det_unit (T := T) hτ _ _ hinv
  obtain ⟨a,c,j,q,ha,hc,hN,hD,hs,_⟩ :=
    selected_readout hτ _ hU.ne_zero (Sum.elim (t u) w) f hf 0 hp hb hpw
      (le_max_right _ _)
  exact ⟨e,u,w,a,c,j,q,hk,hb,hτ,ker,he,hm,hU,
    mixed_period_comparison _ _ hinv hτ _,ha,hc,hN,hD,hs⟩

end Q484.Mixed
