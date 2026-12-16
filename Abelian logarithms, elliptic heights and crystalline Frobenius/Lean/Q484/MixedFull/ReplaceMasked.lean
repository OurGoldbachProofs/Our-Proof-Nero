import Q484.MixedFull.RightGrid
import Q484.MixedFull.ReplaceLaurent
import Q484.ReceivingFull.BadRank
import Q484.Mixed.ClosureField

namespace Q484.Mixed
open Q484.Local MvPolynomial

variable {F K I V : Type} [Field F] [NormedField K] [IsUltrametricDist K]
  [Fintype I] [DecidableEq I]

theorem masked_rightGrid_pair (σ : F →+* K) (x : V → K) (π : Equiv.Perm I)
    (raw : Matrix I I (MvPolynomial V F)) (A R U lift : Matrix I I F)
    (mask : I → I → Prop) (bad : Finset I) (degree : ℕ) (ε : ℝ)
    (hd : ∀ i j, (raw i j).totalDegree ≤ degree)
    (hs : ∀ i ∉ bad, ∀ j, A i j ≠ 0 → mask i j) :
    let original := maskMatrix mask (A.map σ)
    let sample := ((waveShear π raw).map (MvPolynomial.map σ)).map (eval x)
    let residual := (A * R).map σ - original + sample * (1 - (waveShear π U).map σ)
    (lift.map σ).rank ≤ residual.rank →
    (∀ i j, ‖(original - sample) i j‖ ≤ ε) →
    (∀ i j, ‖(residual - lift.map σ) i j‖ ≤ ε) →
    (lift.map σ).rank ≤ bad.card + (1 - R).rank + (1 - U).rank ∧
    (∀ i j, (rightGrid π raw U lift i j).totalDegree ≤ degree) ∧
    ∀ i j, ‖σ ((A * R) i j) - eval x (MvPolynomial.map σ (rightGrid π raw U lift i j))‖ ≤ ε := by
  classical
  have hu : (A.map σ - maskMatrix mask (A.map σ)).rank ≤ bad.card := by
    apply Q484.ReceivingFull.bad_rows σ A _ bad
    intro i hi j
    by_cases hz : A i j = 0
    · by_cases hm : mask i j <;> simp [maskMatrix, hz, hm]
    · simp [maskMatrix, hs i hi j hz]
  exact rightGrid_pair σ x π raw A R U lift _ bad.card degree ε hd hu

theorem masked_packet_descend {B L : Type} [Field B] [NormedField L]
    [Algebra B F] [Algebra B L] (σ : F →ₐ[B] L) (mask : I → I → Prop)
    (A : Matrix I I F) (M : Matrix I I (closureField σ))
    (h : M.map (closureField σ).val = maskMatrix mask (A.map σ)) :
    M = maskMatrix mask (A.map (closureFieldMap σ).toRingHom) := by
  classical
  apply Matrix.ext
  intro i j
  apply (closureField σ).val.injective
  have he := congrArg (fun Z : Matrix I I L => Z i j) h
  by_cases hm : mask i j
  · simp only [maskMatrix, Matrix.of_apply, if_pos hm, Matrix.map_apply] at he ⊢
    exact he
  · simp only [maskMatrix, Matrix.of_apply, if_neg hm, Matrix.map_apply, map_zero] at he ⊢
    exact he

end Q484.Mixed
