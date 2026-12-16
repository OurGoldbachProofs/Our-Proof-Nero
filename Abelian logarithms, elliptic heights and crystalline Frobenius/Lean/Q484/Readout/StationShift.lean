import Q484.Smooth.StationFixed
import Q484.Arch.ShiftedJet

namespace Q484.Readout
open Q484.Smooth Q484.Arch
variable {R Y I T : Type*} [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [DecidableEq T] {N d : ℕ} [NeZero N]

def registerPerm (N : ℕ) [NeZero N] (Y : Type*) (u : R → ℤ) :
    Equiv.Perm (Y × (R → Fin N)) :=
  Equiv.prodCongr (Equiv.refl Y) (shiftLetters N u).symm

theorem register_entry (u : R → ℤ) (i j : Y × (R → Fin N)) :
    blockShiftLetter N Y u i j = if i = registerPerm N Y u j then 1 else 0 := by
  change (1 : Matrix (Y × (R → Fin N)) (Y × (R → Fin N)) ℂ)
    ((registerPerm N Y u).symm i) j = _
  simp only [Matrix.one_apply, Equiv.symm_apply_eq]

theorem register_column (u : R → ℤ) (C : Matrix I (Y × (R → Fin N)) ℂ)
    (i : I) (x : Y × (R → Fin N)) :
    (C * blockShiftLetter N Y u) i x = C i (registerPerm N Y u x) := by
  simp [Matrix.mul_apply, register_entry]

theorem register_shift_iff (u : R → ℤ) (C : Matrix I (Y × (R → Fin N)) ℂ)
    (D : Matrix (Y × (R → Fin N)) I ℂ) (hcd : C * D = 1) (hdc : D * C = 1)
    (S : Finset (Fin d → ℕ)) (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (a : T → (Fin d → ℕ) → ℂ) :
    C * blockShiftLetter N Y u * D = shiftedJet S e p a ↔
      ∀ i x, C i (registerPerm N Y u x) = (shiftedJet S e p a * C) i x := by
  constructor
  · intro h i x
    rw [← h, Matrix.mul_assoc (C * _) D C, hdc, Matrix.mul_one, register_column]
  · intro h
    have he : C * blockShiftLetter N Y u = shiftedJet S e p a * C :=
      Matrix.ext fun i x => (register_column u C i x).trans (h i x)
    rw [he, Matrix.mul_assoc, hcd, Matrix.mul_one]

private theorem column_bound {X : Type*} [Fintype X] [DecidableEq X]
    (A : Matrix I X ℂ) (s : Finset X) (h : ∀ i x, x ∉ s → A i x = 0) :
    A.rank ≤ s.card := by
  let L : Matrix I ↥s ℂ := Matrix.of fun i j => A i j.val
  let B : Matrix ↥s X ℂ := Matrix.of fun j x => if x = j.val then 1 else 0
  have hf : A = L * B := by
    ext i x
    rw [Matrix.mul_apply]
    by_cases hx : x ∈ s
    · rw [Finset.sum_eq_single (⟨x,hx⟩ : ↥s)]
      · simp [L, B]
      · intro j _ hj
        have hn : x ≠ j.val := fun he => hj (Subtype.ext he.symm)
        simp [B, hn]
      · simp
    · rw [h i x hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      have hn : x ≠ j.val := fun he => hx (he.symm ▸ j.property)
      simp [B, hn]
  rw [hf]
  exact (Matrix.rank_mul_le_left L B).trans (by simpa using L.rank_le_card_width)

theorem register_shift_boundary (u : R → ℤ) (C : Matrix I (Y × (R → Fin N)) ℂ)
    (D : Matrix (Y × (R → Fin N)) I ℂ) (hcd : C * D = 1)
    (S : Finset (Fin d → ℕ)) (e : I ≃ T × ↥S) (p : Equiv.Perm T)
    (a : T → (Fin d → ℕ) → ℂ)
    (h : ∀ i (x : Y × (R → Fin N)), x.2 ∉ crossingRows N (-u) →
      C i (registerPerm N Y u x) = (shiftedJet S e p a * C) i x) :
    ∃ L : Matrix I I ℂ, C * blockShiftLetter N Y u * D = shiftedJet S e p a + L ∧
      L.rank ≤ Fintype.card Y * (crossingRows N (-u)).card := by
  refine ⟨(C * blockShiftLetter N Y u - shiftedJet S e p a * C) * D, ?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_assoc (shiftedJet _ _ _ _) C D, hcd, Matrix.mul_one]
    abel
  · apply (Matrix.rank_mul_le_left _ _).trans

    rw [← Finset.card_univ, ← Finset.card_product]
    apply column_bound
    intro i x hx
    have hn : x.2 ∉ crossingRows N (-u) := by simpa using hx
    rw [Matrix.sub_apply, register_column, h i x hn, sub_self]

def registerJetEquiv (N : ℕ) {S : Finset (Fin d → ℕ)} (e : Y ≃ T × ↥S) :
    (Y × (R → Fin N)) ≃ (T × (R → Fin N)) × ↥S where
  toFun x := (((e x.1).1, x.2), (e x.1).2)
  invFun z := (e.symm (z.1.1, z.2), z.1.2)
  left_inv x := by simp
  right_inv z := by simp

theorem register_shift_delta (N : ℕ) [NeZero N] (u : R → ℤ)
    (S : Finset (Fin d → ℕ)) (e : Y ≃ T × ↥S) :
    blockShiftLetter N Y u = shiftedJet S (registerJetEquiv N e) (registerPerm N T u)
      (fun _ w => if w = 0 then (1 : ℂ) else 0) := by
  ext y x
  rw [register_entry]
  let E := registerJetEquiv (R := R) N e
  have he : E (registerPerm N Y u x) = (registerPerm N T u (E x).1, (E x).2) := rfl
  change _ = shiftedJet S E (registerPerm N T u)
    (fun _ w => if w = 0 then (1 : ℂ) else 0) y x
  by_cases hy : y = registerPerm N Y u x
  · rw [if_pos hy, hy]
    simp [shiftedJet, he]
  · rw [if_neg hy]
    simp only [shiftedJet, Matrix.of_apply]
    split
    · rename_i h
      apply Eq.symm
      apply if_neg
      intro hz
      apply hy
      apply E.injective
      rw [he]
      exact Prod.ext h.1 (Subtype.ext (le_antisymm (tsub_eq_zero_iff_le.mp hz) h.2))
    · rfl

end Q484.Readout
