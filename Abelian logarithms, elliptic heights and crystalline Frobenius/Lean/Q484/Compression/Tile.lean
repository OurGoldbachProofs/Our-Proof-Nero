import Q484.Compression.Faces

namespace Q484.Compression

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def tileRows (d Q : ℕ) := (d + Q - 1) / Q

theorem tileRows_cover (d Q : ℕ) (hQ : 0 < Q) : d ≤ tileRows d Q * Q := by
  have h := Nat.mod_add_div (d + Q - 1) Q
  have h' := Nat.mod_lt (d + Q - 1) hQ
  unfold tileRows
  rw [Nat.mul_comm]
  omega

theorem tileRows_minimal (d Q k : ℕ) (hk : k < tileRows d Q) : k * Q < d := by
  have h := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hk)
  unfold tileRows at h
  have hh := h.trans (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at hh
  by_cases hQ : Q = 0
  · simp [tileRows, hQ] at hk
  omega

noncomputable def tileNumber (q : ι → ℕ) : faceBox q ≃ Fin (∏ i, q i) :=
  Fintype.equivFinOfCardEq (by simp [faceBox, Fintype.card_pi])

/-- Split each side into q i intervals of length N. -/
def tileSplit (N : ℕ) (q : ι → ℕ) :
    faceBox (fun i => N * q i) ≃ (faceBox q × (ι → Fin N)) where
  toFun x := (fun i => (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm N (q i)) (x i))).1,
    fun i => (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm N (q i)) (x i))).2)
  invFun y i := Fin.cast (Nat.mul_comm (q i) N) (finProdFinEquiv (y.1 i, y.2 i))
  left_inv x := by
    funext i
    exact congrArg (Fin.cast (Nat.mul_comm (q i) N))
      (finProdFinEquiv.apply_symm_apply (Fin.cast (Nat.mul_comm N (q i)) (x i)))
  right_inv y := by apply Prod.ext <;> funext i <;> simp

noncomputable def tileIndex (N r : ℕ) (q : ι → ℕ) :
    (Fin r × faceBox (fun i => N * q i)) ≃
      (Fin (r * ∏ i, q i) × (ι → Fin N)) :=
  (Equiv.prodCongr (Equiv.refl (Fin r)) (tileSplit N q)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
      (Equiv.prodCongr ((Equiv.prodCongr (Equiv.refl (Fin r)) (tileNumber q)).trans
        finProdFinEquiv) (Equiv.refl _)))

def tileRetained (N d : ℕ) (q : ι → ℕ)
    (j : Fin (tileRows d (∏ i, q i)) × faceBox (fun i => N * q i)) : Prop :=
  (tileIndex N _ q j).1.val < d

theorem tile_before_last (N d : ℕ) (q : ι → ℕ) (_hq : ∀ i, 0 < q i)
    (j : Fin (tileRows d (∏ i, q i)) × faceBox (fun i => N * q i))
    (hj : j.1.val + 1 < tileRows d (∏ i, q i)) : tileRetained N d q j := by
  let b := tileNumber q (tileSplit N q j.2).1
  have h := tileRows_minimal d (∏ i, q i) _ hj
  rw [Nat.succ_mul] at h
  have hb := b.isLt
  change b.val + (∏ i, q i) * j.1.val < d
  rw [Nat.mul_comm]
  omega

noncomputable def tileEquiv (N d : ℕ) (q : ι → ℕ) (hq : ∀ i, 0 < q i) :
    (Fin d × (ι → Fin N)) ≃ {j // tileRetained N d q j} := by
  let e := tileIndex N (tileRows d (∏ i, q i)) q
  have h := tileRows_cover d (∏ i, q i) (Finset.prod_pos fun i _ => hq i)
  let pack : (Fin d × (ι → Fin N)) → Fin (tileRows d (∏ i, q i) * ∏ i, q i) ×
      (ι → Fin N) := fun x => (Fin.castLE h x.1, x.2)
  refine ⟨fun x => ⟨e.symm (pack x), ?_⟩,
    fun y => (⟨(e y.val).1.val, y.property⟩, (e y.val).2), ?_, ?_⟩
  · change (e (e.symm (pack x))).1.val < d
    rw [e.apply_symm_apply]
    exact x.1.isLt
  · intro x
    apply Prod.ext
    · apply Fin.ext
      change (e (e.symm (pack x))).1.val = x.1.val
      rw [e.apply_symm_apply]
      rfl
    · change (e (e.symm (pack x))).2 = x.2
      rw [e.apply_symm_apply]
  · intro y
    apply Subtype.ext
    exact e.symm_apply_apply y.val

end Q484.Compression
