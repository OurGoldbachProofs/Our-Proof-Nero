import Q484.HeightGrid.DiscSelection
import Q484.Division.Disc
import Q484.Upper.NodeLocal
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
open NumberField Module Q484.Readout

variable {U V F : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  [Field F] [NumberField F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable section

def slotCoord (u : U) (v : V) : (U → V → ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun A => A u v
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (U → V → ℂ) →ₗ[ℂ] ℂ)
    1 (fun A => by
      rw [one_mul]
      exact (norm_le_pi_norm (A u) v).trans (norm_le_pi_norm A u))

theorem slotCoord_norm (u : U) (v : V) : ‖slotCoord u v‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro A
  rw [one_mul]
  exact (norm_le_pi_norm (A u) v).trans (norm_le_pi_norm A u)

set_option maxHeartbeats 1000000 in
theorem marked_matrix_select {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) {K : Type} [Field K] [NumberField K] [Algebra K F]
    [FiniteDimensional K F] [Algebra K ℂ] (i : K) (hi : i ^ 2 = -1) (q t : ℕ)
    (d : ℕ) (poly : U → V → Word I J r → MvPolynomial (MarkParam I J) F)
    (node : MarkParam I J → Fin (t*d+1))
    (good : (F →ₐ[ℚ] ℂ) → Prop) [DecidablePred good]
    (hgood : ∀ φ : F →ₐ[K] ℂ, good (φ.restrictScalars ℚ))
    (hconj : ∀ σ, good σ → good (conjEmbedding σ))
    (P R B C D cost : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (hsmall : R ^ (-C) * (finrank ℚ K : ℝ) < 2) (hcost : cost ≤ P * R ^ (B - 1))
    (fw : Q484.Local.complexBallApproximation F)
    (hdisc : ∀ ht : ∃ j, markedPaths row col r f a t d poly node j ≠ 0, discCost (shiftFraction q (markedPaths row col r f a t d poly node) ht) ≤ cost)
    (Y : (F →ₐ[ℚ] ℂ) → U → V → ℂ)
    {δ : ℝ} (hd0 : 0 ≤ δ) (hd1 : δ ≤ 1) :
    let X := fun (σ : F →ₐ[ℚ] ℂ) (u : U) (v : V) =>
      σ (eval (fun i => gridNode F (node i)) (contract row col r f a (poly u v)))
    (∀ i ∈ Finset.univ.filter good, ∀ u v, ‖X i u v - Y i u v‖ ≤ δ) →
    ((∑ i ∈ Finset.univ.filter (fun j => ¬ good j),
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) * ‖X i‖ ^ t) ≤
      (2 : ℝ) ^ (P * R ^ (B - 1))) →
    ((∑ i ∈ Finset.univ.filter good,
      Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V))) *
        (t * δ * (‖X i‖ + 1) ^ t)) ≤
      (2 : ℝ) ^ (-(P * R ^ D) + 2 * P * R ^ (B - 1))) → ∀ b : F,
    ∃ z : F, z - b ∈ sampleShift q (Q484.Upper.nodeRing F) (markedPaths row col r f a t d poly node) ∧
      ‖rawVector z (markedPaths row col r f a t d poly node) - ∑ σ ∈ Finset.univ.filter good, σ z • sampleTensorFrob slotCoord t (Y σ)‖ ≤
      (2 : ℝ) ^ (-(P * R ^ B) + P * R ^ (B - 1)) +
      (2 : ℝ) ^ (-(P * R ^ D) + P * R ^ (B + C + 2) + 2 * P * R ^ (B - 1)) ∧
      ∀ τ ∈ Finset.univ.filter good, ‖τ z‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  intro X he bad budget b
  refine marked_disc_sample row col r f a i hi q t (Q484.Upper.nodeRing F) d poly node good hgood hconj
    P R B C D cost hp hr hsmall hcost (fun m _ => Q484.Upper.nodeRing_mem F m)
    (Q484.Division.discCover_of_fw fw) hdisc slotCoord slotCoord_norm X Y
    (fun _ _ _ => rfl) hd0 hd1 ?_ bad budget b
  intro σ hσ
  exact (pi_norm_le_iff_of_nonneg hd0).mpr fun u =>
    (pi_norm_le_iff_of_nonneg hd0).mpr fun v => he σ hσ u v

end
end Q484.HeightGrid

