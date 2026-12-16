import Q484.Tensor.Block

namespace Q484.Tensor

variable {H A I : Type} {a r : ℕ}

def uniformEmbedding (H : Type) (u : A × I ↪ Fin a × Fin r) :
    ((H × A) × I) ↪ ((H × Fin a) × Fin r) where
  toFun x := ((x.1.1, (u (x.1.2, x.2)).1), (u (x.1.2, x.2)).2)
  inj' := by
    rintro ⟨⟨h,b⟩,i⟩ ⟨⟨k,c⟩,j⟩ hEq
    simp only [Prod.mk.injEq] at hEq
    have he : (b,i) = (c,j) := u.injective (Prod.ext hEq.1.2 hEq.2)
    have hb := congrArg Prod.fst he
    have hi := congrArg Prod.snd he
    exact Prod.ext (Prod.ext hEq.1.1 hb) hi

variable [DecidableEq A] [DecidableEq I]

private theorem uniformEntry (M : A → Matrix H H ℂ) (h k : H) (x y : A × I) :
    repeatedBlock I (Matrix.blockDiagonal M) ((h,x.1),x.2) ((k,y.1),y.2) =
      if x = y then M x.1 h k else 0 := by
  rcases x with ⟨b,i⟩
  rcases y with ⟨c,j⟩
  by_cases hb : b = c <;> by_cases hi : i = j <;>
    simp [repeatedBlock, Matrix.blockDiagonal_apply, hb, hi]

theorem uniformBlock (u : A × I ↪ Fin a × Fin r) (owner : Fin a → Option A)
    (ho : ∀ x, owner (u x).1 = some x.1)
    (M : A → Matrix H H ℂ) (M' : Fin a → Matrix H H ℂ)
    (hM : ∀ j b, owner j = some b → M' j = M b) :
    let e := uniformEmbedding H u
    let B := repeatedBlock (Fin r) (Matrix.blockDiagonal M')
    (∀ x y, B (e x) (e y) = repeatedBlock I (Matrix.blockDiagonal M) x y) ∧
    (∀ x y, y ∉ Set.range e → B (e x) y = 0) ∧
    (∀ x y, y ∉ Set.range e → B y (e x) = 0) := by
  intro e B
  have hne (x : (H × A) × I) (y : (H × Fin a) × Fin r) (hy : y ∉ Set.range e) :
      u (x.1.2,x.2) ≠ (y.1.2,y.2) := by
    intro h
    apply hy
    refine ⟨((y.1.1,x.1.2),x.2), ?_⟩
    have hb := congrArg Prod.fst h
    have hi := congrArg Prod.snd h
    exact Prod.ext (Prod.ext rfl hb) hi
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    refine (uniformEntry M' x.1.1 y.1.1 (u (x.1.2,x.2)) (u (y.1.2,y.2))).trans ?_
    simp only [u.injective.eq_iff, hM _ _ (ho (x.1.2,x.2))]
    exact (uniformEntry M x.1.1 y.1.1 (x.1.2,x.2) (y.1.2,y.2)).symm
  · intro x y hy
    exact (uniformEntry M' x.1.1 y.1.1 (u (x.1.2,x.2)) (y.1.2,y.2)).trans
      (ite_eq_right (hne x y hy))
  · intro x y hy
    exact (uniformEntry M' y.1.1 x.1.1 (y.1.2,y.2) (u (x.1.2,x.2))).trans
      (ite_eq_right (hne x y hy).symm)

theorem uniformBlockZero (u : A × I ↪ Fin a × Fin r) (owner : Fin a → Option A)
    (ho : ∀ x, owner (u x).1 = some x.1) (M : A → Matrix H H ℂ) :
    let e := uniformEmbedding H u
    let B := repeatedBlock (Fin r) (Matrix.blockDiagonal (fun j => (owner j).elim 0 M))
    (∀ x y, B (e x) (e y) = repeatedBlock I (Matrix.blockDiagonal M) x y) ∧
    (∀ x y, y ∉ Set.range e → B (e x) y = 0) ∧
    (∀ x y, y ∉ Set.range e → B y (e x) = 0) := by
  exact uniformBlock u owner ho M (fun j => (owner j).elim 0 M)
    (by intro j b hj; rw [hj]; rfl)

end Q484.Tensor
