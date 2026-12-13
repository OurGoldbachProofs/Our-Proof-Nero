import HistoryPureNewFacts
import HistoryPair
import MarkerAPI

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p w z : Y.coord → ℚ} {t : X.coord → ℚ} {j : Y.coord} {u : X.coord}

/-- A signed fresh sum has twice its petal multiplier at each root coordinate. -/
theorem pair_multiplier (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (new : w = left t + right t ∨ w = -(left t + right t)) :
    ∃ e : ℚ, e ≠ 0 ∧
      (∀ i, D.side i = none → w i = 2 * e * t (D.fold i)) ∧
      (∀ i, D.side i ≠ none → w i = e * t (D.fold i)) := by
  obtain ⟨e,ne,f⟩ : ∃ e : ℚ, e ≠ 0 ∧ ∀ i, w i = e * (left t + right t) i := by
    rcases new with h|h
    · exact ⟨1,one_ne_zero,by intro i; rw [h,one_mul]⟩
    · exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by intro i; rw [h,Pi.neg_apply,neg_one_mul]⟩
  refine ⟨e,ne,?_,?_⟩
  · intro i hi
    have a : left t i = t (D.fold i) :=
      (congrArg (left t) (D.onL i (Or.inl hi))).symm.trans (hl.1 _ _)
    have b : right t i = t (D.fold i) :=
      (congrArg (right t) (D.onR i (Or.inl hi))).symm.trans (hr.1 _ _)
    rw [f,Pi.add_apply,a,b]
    ring
  · intro i hi
    have sep : l (D.fold i) ≠ r (D.fold i) := by
      intro eq
      have li := (D.cover i).elim id (fun h => eq.trans h)
      have ri := eq.symm.trans li
      have a := D.ls (D.fold i)
      have b := D.rs (D.fold i)
      rw [li] at a
      rw [ri] at b
      unfold together at a b
      grind
    have val := twin_values D hl hr t (D.fold i) sep
    rw [f]
    rcases D.cover i with h|h
    · rw [h] at val; rw [val.1]
    · rw [h] at val; rw [val.2]

theorem pair_opposite (D : Twin l r)
    {a : Y.coord} {b c : Bool} (ne : b ≠ c) (ha : D.side a = some b) :
    ∃ a', D.side a' = some c ∧ D.fold a' = D.fold a := by
  have sep : l (D.fold a) ≠ r (D.fold a) := by
    intro eq
    have li := (D.cover a).elim id (fun h => eq.trans h)
    have ri := eq.symm.trans li
    have A := D.ls (D.fold a)
    have B := D.rs (D.fold a)
    rw [li,ha] at A
    rw [ri,ha] at B
    unfold together at A B
    grind
  cases c with
  | false => exact ⟨_,(D.separated sep).1,D.left _⟩
  | true => exact ⟨_,(D.separated sep).2,D.right _⟩

/-- On two right coordinates lying over the same source, the old endpoint
cannot have both the centre's amplitude and its negative double. -/
theorem pair_mixed_old
    {s : Y.coord → σ} {a a' : Y.coord}
    (C : Centre Y s side ξ y p j) (sh : Shape Y s side ξ x y z)
    (pj : p j ≠ 0) (zj : z j = p j)
    (right : side (s a) = some true) (same : s a' = s a)
    (pa : p a ≠ 0) (za : z a' = -(2 * p a)) : False := by
  obtain ⟨scale,nz,base⟩ := C.scale
  obtain ⟨amp,_,coeff,_⟩ := sh.amplitude
  have bj : y (s j) ≠ 0 := fun h => pj (by rw [base j C.right pj,h,mul_zero])
  have ba : y (s a) ≠ 0 := fun h => pa (by rw [base a right pa,h,mul_zero])
  have zna : z a' ≠ 0 := by rw [za]; exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) pa)
  have cj := coeff j C.right (by rwa [zj])
  have ca := coeff a' (by rwa [same]) zna
  have fj : scale = 2 * amp ∨ scale = amp := by
    have f := zj.trans (base j C.right pj)
    rcases cj with h|⟨h,_⟩
    · exact Or.inl (mul_right_cancel₀ bj (f.symm.trans h))
    · exact Or.inr (mul_right_cancel₀ bj (f.symm.trans h))
  have fa : -(2 * scale) = 2 * amp ∨ -(2 * scale) = amp := by
    have f : z a' = -(2 * scale) * y (s a) := by
      rw [za,base a right pa,neg_mul,mul_assoc]
    rcases ca with h|⟨h,_⟩ <;> rw [same] at h
    · exact Or.inl (mul_right_cancel₀ ba (f.symm.trans h))
    · exact Or.inr (mul_right_cancel₀ ba (f.symm.trans h))
  apply nz
  rcases fj with h|h <;> rcases fa with g|g <;> linarith

#print axioms pair_multiplier
#print axioms pair_mixed_old
end E949.History
