import Q484.Tensor.Block

noncomputable section
namespace Q484.Compression
open Q484.Tensor

def cosetEquiv (I A J D W : Type) :
    (((J × W) × (A × D)) × I) ≃ (((J × (D × W)) × A) × I) where
  toFun | (((j,w),(a,d)),i) => (((j,d,w),a),i)
  invFun | (((j,d,w),a),i) => (((j,w),(a,d)),i)
  left_inv _ := rfl
  right_inv _ := rfl

variable {Ξ A J D W : Type}
  (M : Ξ → A → Matrix (J × (D × W)) (J × (D × W)) ℂ)

def cosetLetter (l : Ξ) (ad : A × D) : Matrix (J × W) (J × W) ℂ :=
  (M l ad.1).submatrix (fun x => (x.1,ad.2,x.2)) (fun x => (x.1,ad.2,x.2))

variable [Fintype J] [Fintype D] [Fintype W]
  [DecidableEq J] [DecidableEq D] [DecidableEq W]

theorem coset_word_entry
    (hM : ∀ l a x y, x.2.1 ≠ y.2.1 → M l a x y = 0)
    (w : List Ξ) (a : A) (j : J) (d : D) (u : W) (k : J) (e : D) (v : W) :
    (w.map fun l => M l a).prod (j,d,u) (k,e,v) =
      if d = e then (w.map fun l => cosetLetter M l (a,d)).prod (j,u) (k,v) else 0 := by
  induction w generalizing j d u with
  | nil =>
    by_cases hd : d = e
    · subst e; simp [Matrix.one_apply]
    · simp [Matrix.one_apply, hd]
  | cons l w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type]
    have hs (b : J) :
        (∑ t : D, ∑ z : W, M l a (j,d,u) (b,t,z) *
          (w.map fun r => M r a).prod (b,t,z) (k,e,v)) =
        ∑ z : W, M l a (j,d,u) (b,d,z) *
          (w.map fun r => M r a).prod (b,d,z) (k,e,v) := by
      rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
      intro t _ ht
      exact Finset.sum_eq_zero fun z _ => by
        rw [hM l a (j,d,u) (b,t,z) (Ne.symm ht), zero_mul]
    simp only [hs]
    simp only [ih]
    by_cases hd : d = e <;> simp [hd, cosetLetter]

variable [DecidableEq A]

theorem coset_reindex (I : Type) [DecidableEq I]
    (M : Ξ → A → Matrix (J × (D × W)) (J × (D × W)) ℂ)
    (hM : ∀ l a x y, x.2.1 ≠ y.2.1 → M l a x y = 0) (w : List Ξ) :
    (repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M l a).prod))).submatrix
      (cosetEquiv I A J D W) (cosetEquiv I A J D W) =
    repeatedBlock I (Matrix.blockDiagonal
      (fun ad => (w.map fun l => cosetLetter M l ad).prod)) := by
  ext ⟨⟨⟨j,u⟩,⟨a,d⟩⟩,i⟩ ⟨⟨⟨k,v⟩,⟨b,e⟩⟩,r⟩
  by_cases ha : a = b
  · subst b
    by_cases hd : d = e
    · subst e
      simp [cosetEquiv, repeatedBlock, Matrix.blockDiagonal_apply, coset_word_entry M hM]
    · simp [cosetEquiv, repeatedBlock, Matrix.blockDiagonal_apply, coset_word_entry M hM,
        hd, Ne.symm hd]
  · simp [cosetEquiv, repeatedBlock, Matrix.blockDiagonal_apply, ha, Ne.symm ha]

end Q484.Compression
