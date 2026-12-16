import Q473Plus.Lie.ColumnEval
import Q473Plus.Lie.ColumnBound
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

variable {r : ℕ} {σ K : Type} [NormedField K]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ)
    (ev : MvPolynomial σ ℤ →+* K)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (x : Fin (3*r) → K)
    (P : Matrix (Fin (3*r)) (Fin (3*r)) K) (Q : Matrix (Fin (3*r)) (Fin r) K)

noncomputable def errorMap : (Fin (3*r) → K) →ₗ[K] (Fin (3*r) → K) :=
  (tripleEquiv K r).symm.toLinearMap.comp ((linearD B (unpack3 x)).comp
      ((tripleEquiv K r).toLinearMap.comp P.mulVecLin)) +
    Q.mulVecLin.comp ((linearE B (unpack3 x)).comp (tripleEquiv K r).toLinearMap) -
      LinearMap.id

theorem error_column
    (hb : ∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j)
    {u : Fin 3 → K} {p : K → Prop}
    (h : (bracketTensor b f).equations ev 1 p x P Q u)
    (i j : Fin (3*r)) : p (errorMap B x P Q (Pi.single j 1) i) := by
  obtain ⟨t,k,rfl⟩ := pos3_surjective i
  obtain ⟨v,l,rfl⟩ := pos3_surjective j
  have he := h.2.1 (pos3 t k) (pos3 v l)
  rw [matrix_row b f ev x P Q t v k l] at he
  have col : P.mulVec (Pi.single (pos3 v l) 1) = fun a => P a (pos3 v l) := by
    ext a
    simp [Matrix.mulVec,dotProduct,Pi.single_apply,mul_ite]
  change p (pack3 (differential B (unpack3 x)
    (unpack3 (P.mulVec (Pi.single (pos3 v l) 1)))) (pos3 t k) +
    Q.mulVec (boundary B (unpack3 x) (unpack3 (Pi.single (pos3 v l) 1))) (pos3 t k) -
      (Pi.single (pos3 v l) (1:K) : Fin (3*r) → K) (pos3 t k))
  rw [col,differential_entry b ev B hb]
  simpa only [Matrix.mulVec,dotProduct,boundary_entry b ev B hb,Pi.single_apply,one_pow] using he

end Q473Plus.Lie.Grid
