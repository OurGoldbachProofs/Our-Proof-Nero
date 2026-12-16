import Q484.CompareFull.TransportField
import Q484.Smooth.GlobalShiftJointField

namespace Q484.CompareFull
open Q484.Smooth Q484.TraceNext Q484.Spectral
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

variable {K R G : Type} [Field K] [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    (T Y : Type) [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y] {d J : ℕ}
local notation "F" => (JetIndex d J × G)
local notation "Rows" => (Y × ((T × (R → G)) × (R → JetIndex d J)))

private def expandRows : Rows ≃ ((R → F) × (T × Y)) where
  toFun x := (fun r => (x.2.2 r, x.2.1.2 r), x.2.1.1, x.1)
  invFun x := (x.2.2, ((x.2.1, fun r => (x.1 r).2), fun r => (x.1 r).1))
  left_inv _ := rfl
  right_inv _ := rfl

private def expandCore (U : R → Matrix F F K) : Matrix (R → F) (R → F) K :=
  Matrix.of fun x y => ∏ r, U r (x r) (y r)

private theorem expandBlock (U : R → Matrix F F K) :
    globalBlocks (fun _ : Y => globalShiftJointField T U) =
      (Matrix.blockDiagonal (fun _ : T × Y => expandCore U)).submatrix
        (expandRows T Y) (expandRows T Y) := by
  ext ⟨a,⟨b,x⟩,u⟩ ⟨c,⟨e,y⟩,v⟩ : 1
  by_cases h : a = c <;> by_cases h' : b = e <;>
    simp [globalBlocks, Matrix.blockDiagonal_apply, globalShiftJointField_apply,
      expandRows, expandCore, h, h']

private theorem expandMul (U V : R → Matrix F F K) :
    globalBlocks (fun _ : Y => globalShiftJointField T U) *
      globalBlocks (fun _ : Y => globalShiftJointField T V) =
      globalBlocks (fun _ : Y => globalShiftJointField T (fun r => U r * V r)) := by
  have h : expandCore U * expandCore V = expandCore (fun r => U r * V r) := by
    ext x y : 1
    simp only [Matrix.mul_apply, expandCore, Matrix.of_apply]
    rw [Fintype.prod_sum (fun r (z : F) => U r (x r) z * V r z (y r))]
    simp only [Finset.prod_mul_distrib]
  rw [expandBlock, expandBlock, expandBlock,
    ← gaugeSubmatrixMul _ (expandRows T Y) _,
    ← Matrix.blockDiagonal_mul (fun _ : T × Y => expandCore U) (fun _ => expandCore V)]
  simp only [h]

private theorem expandOne :
    globalBlocks (fun _ : Y => globalShiftJointField T
      (fun _ : R => (1 : Matrix F F K))) = 1 := by
  have h : expandCore (fun _ : R => (1 : Matrix F F K)) = 1 := by
    ext x y : 1
    by_cases h : x = y
    · subst y
      simp [expandCore]
    · simp only [Matrix.one_apply, if_neg h, expandCore, Matrix.of_apply]
      obtain ⟨r,hr⟩ := not_forall.mp (mt funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)
  rw [expandBlock,h]
  ext x y : 1
  simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Matrix.one_apply]
  have he : x = y ↔ (expandRows T Y (R := R) (G := G) (d := d) (J := J) x).1 =
      (expandRows T Y y).1 ∧ (expandRows T Y x).2 = (expandRows T Y y).2 :=
    (expandRows T Y).injective.eq_iff.symm.trans Prod.ext_iff
  split_ifs <;> first | rfl | (exfalso; tauto)

private theorem expandSingle (i : R) (M : Matrix F F K) :
    fieldOriginalShift T Y i M =
      globalBlocks (fun _ : Y => globalShiftJointField T
        (fun j => if j = i then M else 1)) := by
  have h (x y : R → F) :
      (∏ j, (if j = i then M else 1) (x j) (y j)) =
      if (∀ j, j ≠ i → x j = y j) then M (x i) (y i) else 0 := by
    by_cases he : ∀ j, j ≠ i → x j = y j
    · rw [if_pos he, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg hj, Matrix.one_apply, if_pos (he j hj)]
      · simp
    · rw [if_neg he]
      obtain ⟨j,hj'⟩ := not_forall.mp he
      obtain ⟨hj,hne⟩ := not_imp.mp hj'
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [if_neg hj, Matrix.one_apply, if_neg hne]
  ext ⟨a,⟨b,x⟩,u⟩ ⟨c,⟨e,y⟩,v⟩ : 1
  have hh := h (fun r => (u r,x r)) (fun r => (v r,y r))
  by_cases ha : a = c <;> by_cases hb : b = e <;>
    simp only [fieldOriginalShift, originalEquiv, Matrix.of_apply, Equiv.coe_fn_mk,
      globalBlocks, Matrix.submatrix_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply,
      globalShiftJointField_apply, hh] <;> simp [ha,hb]

private theorem expandList (U : R → Matrix F F K) (w : List R) (h : w.Nodup) :
    (w.map fun r => fieldOriginalShift T Y r (U r)).prod =
      globalBlocks (fun _ : Y => globalShiftJointField T
        (fun r => if r ∈ w then U r else 1)) := by
  induction w with
  | nil => simpa using (expandOne (K := K) (R := R) (G := G) (d := d) (J := J) T Y).symm
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.prod_cons,ih hw,expandSingle,expandMul]
    have he : (fun r => (if r = a then U a else 1) * (if r ∈ w then U r else 1)) =
        (fun r => if r ∈ a :: w then U r else 1) := by
      funext r
      by_cases hr : r = a
      · subst r
        simp [ha]
      · simp [hr]
    rw [he]

theorem expandShift {k : ℕ} {β : Type} [Fintype β] [DecidableEq β]
    (pick : Fin k → β) (U : Fin k × β → Matrix F F K)
    (hs : ∀ r : Fin k × β, r.2 ≠ pick r.1 → U r = 1) :
    globalBlocks (fun _ : Y => globalShiftJointField T U) =
      ((List.ofFn fun a : Fin k => (a,pick a)).map fun r =>
        fieldOriginalShift T Y r (U r)).prod := by
  let w := List.ofFn fun a : Fin k => (a,pick a)
  have hn : w.Nodup := by
    simpa [w,List.finRange,List.map_ofFn,Function.comp_def] using
      (List.nodup_finRange k).map (f := fun a => (a,pick a))
        (fun _ _ e => congrArg Prod.fst e)
  rw [expandList T Y U w hn]
  have he : (fun r => if r ∈ w then U r else 1) = U := by
    funext r
    split
    · rfl
    · rename_i hr
      exact (hs r fun h => hr (List.mem_ofFn.mpr ⟨r.1, Prod.ext rfl h.symm⟩)).symm
  rw [he]

#print axioms expandShift
end
end Q484.CompareFull


