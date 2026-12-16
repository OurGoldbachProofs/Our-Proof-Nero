import Q473Plus.Lie.BracketLinear
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas
variable {r : ℕ} {σ R : Type} [CommRing R]
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* R)
    (x : Fin (3*r) → R)

noncomputable def coordBracket (t v : Fin 3) (k : Fin r) (x y : Fin (3*r) → R) :=
  ∑ i, ∑ j, ev (poly id (b k i j)) * x (pos3 t i) * y (pos3 v j)

theorem matrix_row (P : Fin (3*r) → Fin (3*r) → R) (Q : Fin (3*r) → Fin r → R)
    (t v : Fin 3) (k j : Fin r) :
    let a := bracketTensor b f
    let K := pos3 t k
    let J := pos3 v j
    (∑ i, ((∑ l, (ev (poly id (a.B K i l)) * x i * P l J +
      ev (poly id (a.B K i l)) * P i J * x l)) -
      ev (poly id (a.L K i)) * 1 * P i J)) +
    (∑ h, ∑ i, ev (poly id (a.E h i J)) * Q K h * x i) =
    coordBracket b ev (t+1) (t+2) k x (fun i => P i J) +
    coordBracket b ev (t+1) (t+2) k (fun i => P i J) x -
    (weight t : R) * P (pos3 (mate t) k) J +
    (∑ h, Q K h * ∑ i, ev (poly id (b h i j)) * x (pos3 v i)) := by
  dsimp only
  simp only [mul_one,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [bracket_row b f ev x (fun i => P i (pos3 v j)),
    bracket_row b f ev (fun i => P i (pos3 v j)) x,
    linear_row b f ev (fun i => P i (pos3 v j))]
  unfold coordBracket
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [← boundary_row b f ev x v h j,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end Q473Plus.Lie.Grid

