import Q473Plus.Lie.OperatorRows
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple
variable {r : ℕ} {σ K : Type} [NormedField K] [IsUltrametricDist K]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (x : Fin (3*r) → K)
    (P : Matrix (Fin (3*r)) (Fin (3*r)) K) (Q : Matrix (Fin (3*r)) (Fin r) K)

noncomputable def recoverP : Coords (Fin r → K) →ₗ[K] Coords (Fin r → K) :=
  (tripleEquiv K r).toLinearMap.comp (P.mulVecLin.comp (tripleEquiv K r).symm.toLinearMap)

noncomputable def recoverQ : (Fin r → K) →ₗ[K] Coords (Fin r → K) :=
  (tripleEquiv K r).toLinearMap.comp Q.mulVecLin

theorem split_norm
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    {u : Fin 3 → K} {c d : ℝ} (hd : 0 ≤ d)
    (h : (bracketTensor b f).equations ev 1 (fun z => ‖z‖ ≤ c ∧ ‖z‖ ≤ d) x P Q u)
    (z : Coords (Fin r → K)) :
    ‖differential B (unpack3 x) (recoverP P z) + recoverQ Q (boundary B (unpack3 x) z) - z‖ ≤
      d * ‖z‖ := by
  have hnorm := column_bound (errorMap B x P Q) hd
    (fun i j => (error_column b f ev B x P Q hb h i j).2) ((tripleEquiv K r).symm z)
  have ne (w : Coords (Fin r → K)) : ‖(tripleEquiv K r).symm w‖ = ‖w‖ := by
    rw [← norm_unpack3,← tripleEquiv_apply,LinearEquiv.apply_symm_apply]
  rw [ne] at hnorm
  rw [← ne]
  rw [map_sub,map_add]
  unfold errorMap at hnorm
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe,LinearMap.id_apply,LinearEquiv.apply_symm_apply] at hnorm
  unfold recoverQ
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  exact hnorm

end Q473Plus.Lie.Grid
