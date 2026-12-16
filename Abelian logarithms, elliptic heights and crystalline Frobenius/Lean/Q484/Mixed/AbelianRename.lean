import Mathlib

namespace Q484.Mixed
open MvPolynomial

variable {I T F L : Type} [Field F] [NormedField L]

/-- Adding torus variables leaves the abelian coefficients independent
of the chosen torus coordinates. -/
theorem abelian_rename_eval (σ : F →+* L) (v : I → L) (w : T → L)
    (P : MvPolynomial I F) :
    eval (Sum.elim v w) (MvPolynomial.map σ (rename Sum.inl P)) =
      eval v (MvPolynomial.map σ P) := by
  let : Algebra F L := σ.toAlgebra
  change eval (Sum.elim v w) (MvPolynomial.map (algebraMap F L) (rename Sum.inl P)) =
    eval v (MvPolynomial.map (algebraMap F L) P)
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, ← aeval_def, ← aeval_def, aeval_rename]
  rfl

theorem abelian_rename_degree (T : Type) (P : ℕ → MvPolynomial I F) {extra : ℕ}
    (hd : ∀ h, (P h).totalDegree ≤ h + extra) (h : ℕ) :
    (rename (Sum.inl : I → I ⊕ T) (P h)).totalDegree ≤ h + extra :=
  (totalDegree_rename_le _ _).trans (hd h)

theorem abelian_rename_hasSum (σ : F →+* L) (v : I → L) (w : T → L)
    (P : ℕ → MvPolynomial I F) {b : L}
    (hs : HasSum (fun h => eval v (MvPolynomial.map σ (P h))) b) :
    HasSum (fun h => eval (Sum.elim v w) (MvPolynomial.map σ (rename Sum.inl (P h)))) b := by
  simpa only [abelian_rename_eval] using hs

theorem abelian_rename_bound (σ : F →+* L) (v : I → L) (w : T → L)
    (P : ℕ → MvPolynomial I F) {B : ℝ}
    (hb : ∀ h, ‖eval v (MvPolynomial.map σ (P h))‖ ≤ B * (1/2 : ℝ)^h) (h : ℕ) :
    ‖eval (Sum.elim v w) (MvPolynomial.map σ (rename Sum.inl (P h)))‖ ≤
      B * (1/2 : ℝ)^h := by
  rw [abelian_rename_eval]
  exact hb h

end Q484.Mixed
