import Q484.Local.WholeRank
import Q484.Local.WholeDegree
import Q484.Local.Replacement

namespace Q484.Mixed
open Q484.Local MvPolynomial
noncomputable section
variable {F I V : Type} [Field F] [Fintype I] [DecidableEq I]

def rightGrid (π : Equiv.Perm I) (raw : Matrix I I (MvPolynomial V F))
    (U lift : Matrix I I F) : Matrix I I (MvPolynomial V F) :=
  waveShear π raw * (waveShear π U).map C + lift.map C

theorem rightGrid_eval {K : Type} [Field K] (σ : F →+* K) (x : V → K)
    (π : Equiv.Perm I) (raw : Matrix I I (MvPolynomial V F)) (U lift : Matrix I I F) :
    ((rightGrid π raw U lift).map (MvPolynomial.map σ)).map (eval x) =
      ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x) *
        (waveShear π U).map σ + lift.map σ := by
  ext i j
  simp only [rightGrid, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply,
    map_add, map_sum, map_mul, MvPolynomial.map_C, eval_C]

theorem rightGrid_node {K : Type} [Field K] (σ : F →+* K) (x : V → K)
    (π : Equiv.Perm I) (raw : Matrix I I (MvPolynomial V F)) (U lift : Matrix I I F) :
    (((rightGrid π raw U lift).map (MvPolynomial.map σ)).map (eval x) -
      ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)).rank ≤
      lift.rank + (1 - U).rank := by
  rw [rightGrid_eval]
  let B := ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)
  have h := whole_error_rank σ π lift U 0 (-B)
  rw [sub_zero, neg_mul, mul_sub, mul_one] at h
  have eq : B * (waveShear π U).map σ + lift.map σ - B =
      lift.map σ + -(B - B * (waveShear π U).map σ) := by abel
  rw [eq]
  exact h.trans (Nat.add_le_add (wave_rank_scalar σ lift) le_rfl)

theorem rightGrid_pair {K : Type} [NormedField K] [IsUltrametricDist K]
    (σ : F →+* K) (x : V → K) (π : Equiv.Perm I)
    (raw : Matrix I I (MvPolynomial V F)) (A R U lift : Matrix I I F)
    (original : Matrix I I K) (deleted degree : ℕ) (ε : ℝ)
    (hd : ∀ i j, (raw i j).totalDegree ≤ degree)
    (hu : (A.map σ - original).rank ≤ deleted) :
    let sample := ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)
    let residual := (A * R).map σ - original + sample * (1 - (waveShear π U).map σ)
    (lift.map σ).rank ≤ residual.rank →
    (∀ i j, ‖(original - sample) i j‖ ≤ ε) →
    (∀ i j, ‖(residual - lift.map σ) i j‖ ≤ ε) →
    (lift.map σ).rank ≤ deleted + (1 - R).rank + (1 - U).rank ∧
    (∀ i j, (rightGrid π raw U lift i j).totalDegree ≤ degree) ∧
    ∀ i j, ‖σ ((A * R) i j) - eval x (MvPolynomial.map σ (rightGrid π raw U lift i j))‖ ≤ ε := by
  intro sample residual hr ht hl
  refine ⟨hr.trans (whole_both_rank σ π A R U original sample deleted hu),
    wholeDegree (waveShear π raw) (waveShear π U) lift (fun i j => hd (π i) (π j)), ?_⟩
  intro i j
  change ‖((A * R).map σ - ((rightGrid π raw U lift).map (MvPolynomial.map σ)).map (eval x)) i j‖ ≤ ε
  rw [rightGrid_eval, replacement_error_identity _ original, Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ht i j) (hl i j))

end
end Q484.Mixed
