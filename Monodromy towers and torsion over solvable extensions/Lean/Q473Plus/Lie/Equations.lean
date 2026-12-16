import Q473Plus.Lie.System
namespace Q473Plus.Lie.Grid.Tensors
open Q473Plus.Effect.Atlas
variable {n r : ℕ} {R σ : Type} [CommRing R] (a : Tensors (Formula ℤ σ) n r)
    (ev : MvPolynomial σ ℤ →+* R) (q : R) (p : R → Prop)

def equations (x : Fin n → R) (P : Fin n → Fin n → R) (Q : Fin n → Fin r → R)
    (u : Fin 3 → R) : Prop :=
  (∀ k, p (∑ i, ((∑ j, ev (poly id (a.B k i j)) * x i * x j) -
    ev (poly id (a.L k i)) * q * x i))) ∧
  (∀ k j, p ((∑ i, ((∑ l, (ev (poly id (a.B k i l)) * x i * P l j +
      ev (poly id (a.B k i l)) * P i j * x l)) -
      ev (poly id (a.L k i)) * q * P i j)) +
    (∑ h, ∑ i, ev (poly id (a.E h i j)) * Q k h * x i) -
    (if k = j then q^2 else 0))) ∧
  p ((∑ t, ∑ i, ev (poly id (a.φ t i)) * x i * u t) - q^2)

theorem equations_iff :
    (∃ y, ∀ j, p (rowValue (a.system j) ev q y)) ↔
      ∃ x P Q u, a.equations ev q p x P Q u := by
  constructor
  · rintro ⟨y,hy⟩
    have h := (a.system_iff (fun l => p (rowValue l ev q y))).mp hy
    simp only [eval_residual,eval_split,eval_detect] at h
    exact ⟨fun i => y ((slots n r).x i),fun i j => y ((slots n r).P i j),
      fun i j => y ((slots n r).Q i j),fun i => y ((slots n r).u i),h⟩
  · rintro ⟨x,P,Q,u,h⟩
    obtain ⟨y,hx,hP,hQ,hu⟩ := assign x P Q u
    refine ⟨y,(a.system_iff (fun l => p (rowValue l ev q y))).mpr ?_⟩
    simp only [eval_residual,eval_split,eval_detect,hx,hP,hQ,hu]
    exact h

end Q473Plus.Lie.Grid.Tensors
