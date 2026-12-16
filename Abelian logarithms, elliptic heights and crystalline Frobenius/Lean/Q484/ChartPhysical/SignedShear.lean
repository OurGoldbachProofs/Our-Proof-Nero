import Q484.Local.WaveShear
import Q484.General.NodeFactorRank

namespace Q484.ChartPhysical
open Q484.Local MvPolynomial NumberField

variable {X V F : Type} [Fintype X] [Field F] (π : Equiv.Perm X)
    (raw : Matrix X X (MvPolynomial V F)) (corr lift : Matrix X X F)

theorem signedShear :
    (waveShear π raw * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)).submatrix π.symm π.symm =
      raw * corr.map (C : F →+* MvPolynomial V F) + (lift.submatrix π.symm π.symm).map (C : F →+* MvPolynomial V F) := by
  rw [waveShear_polynomial]
  apply Matrix.ext
  intro i j
  simp only [Matrix.submatrix_apply, Matrix.add_apply, Matrix.map_apply, waveShear,
    Equiv.apply_symm_apply]

theorem signedShearRank :
    (lift.submatrix π.symm π.symm).rank = lift.rank := by
  rw [Matrix.rank_submatrix]

theorem signedShearEntries (P : MvPolynomial V F → Prop)
    (h : ∀ i j, P ((waveShear π raw * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)) i j)) :
    ∀ i j, P ((raw * corr.map (C : F →+* MvPolynomial V F) + (lift.submatrix π.symm π.symm).map (C : F →+* MvPolynomial V F)) i j) := by
  rw [← signedShear]
  exact fun i j => h (π.symm i) (π.symm j)

theorem signedShearBounds [NumberField F] (S : ℝ)
    (hd : ∀ i j, (((waveShear π raw * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)) i j).totalDegree : ℝ) ≤ S)
    (hc : ∀ (τ : InfinitePlace F) i j a,
      ‖τ.embedding (((waveShear π raw * (waveShear π corr).map (C : F →+* MvPolynomial V F) + lift.map (C : F →+* MvPolynomial V F)) i j).coeff a)‖ ≤ Real.exp S) :
    let B := raw * corr.map (C : F →+* MvPolynomial V F) + (lift.submatrix π.symm π.symm).map (C : F →+* MvPolynomial V F)
    (∀ i j, ((B i j).totalDegree : ℝ) ≤ S) ∧
    (∀ (τ : InfinitePlace F) i j a, ‖τ.embedding ((B i j).coeff a)‖ ≤ Real.exp S) := by
  intro B
  exact ⟨signedShearEntries π raw corr lift (fun f => (f.totalDegree : ℝ) ≤ S) hd,
    fun τ => signedShearEntries π raw corr lift
      (fun f => ∀ a, ‖τ.embedding (f.coeff a)‖ ≤ Real.exp S) (hc τ)⟩

theorem signedShearNodeRank [DecidableEq X] {K : Type} [Field K] (ρ : F →+* K) (y : V → F) :
    let B := raw * corr.map (C : F →+* MvPolynomial V F) + (lift.submatrix π.symm π.symm).map (C : F →+* MvPolynomial V F)
    ((B.map (eval y)).map ρ - (raw.map (eval y)).map ρ).rank ≤
      (1 - corr).rank + lift.rank := by
  intro B
  have h := General.node_factor_rank ρ y raw corr (lift.submatrix π.symm π.symm)
  rw [signedShearRank] at h
  exact h

#print axioms signedShear
#print axioms signedShearRank
#print axioms signedShearBounds
#print axioms signedShearNodeRank
end Q484.ChartPhysical
