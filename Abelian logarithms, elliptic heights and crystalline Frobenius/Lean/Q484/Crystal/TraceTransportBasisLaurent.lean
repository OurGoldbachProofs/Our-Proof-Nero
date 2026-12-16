import Mathlib

namespace Q484.Crystal
open Polynomial
noncomputable section
variable {R : Type*} [CommRing R]

def traceLaurentPos : ℕ ↪ ℤ := ⟨fun n => n, by intro a b h; dsimp at h; omega⟩
def traceLaurentNeg (i : Fin 3) : ℕ ↪ ℤ :=
  ⟨fun n => -(i.val : ℤ) - n, by intro a b h; dsimp at h; omega⟩

def traceLaurentLeft (u : Fin 3 → R[X]) (i : Fin 3) : ℤ →₀ R :=
  Finsupp.embDomain traceLaurentPos (u i).toFinsupp.coeff

def traceLaurentRight (v : Fin 3 → R[X]) (i : Fin 3) : ℤ →₀ R :=
  Finsupp.embDomain (traceLaurentNeg i) (v i).toFinsupp.coeff

def traceLaurentConst (c : R) (i : Fin 3) : R[X] := if i = 0 then C c else 0
def traceLaurentGap (c : R) (i : Fin 3) : ℤ →₀ R := if i = 2 then Finsupp.single (-1) c else 0

theorem trace_laurent_left (u : Fin 3 → R[X]) (i : Fin 3) (j : ℤ) :
    traceLaurentLeft u i j = if 0 ≤ j then (u i).coeff j.toNat else 0 := by
  unfold traceLaurentLeft
  split
  · have e : traceLaurentPos j.toNat = j := by change (j.toNat : ℤ) = j; omega
    exact (congrArg (Finsupp.embDomain traceLaurentPos (u i).toFinsupp.coeff) e.symm).trans
      (Finsupp.embDomain_apply_self _ _ _)
  · apply Finsupp.embDomain_of_notMem_range
    rintro ⟨n,hn⟩
    change (n : ℤ) = j at hn
    omega

theorem trace_laurent_right (v : Fin 3 → R[X]) (i : Fin 3) (j : ℤ) :
    traceLaurentRight v i j =
      if j ≤ -(i.val : ℤ) then (v i).coeff (-(i.val : ℤ) - j).toNat else 0 := by
  unfold traceLaurentRight
  split
  · have e : traceLaurentNeg i (-(i.val : ℤ) - j).toNat = j := by
      change -(i.val : ℤ) - ((-(i.val : ℤ) - j).toNat : ℤ) = j
      omega
    exact (congrArg (Finsupp.embDomain (traceLaurentNeg i) (v i).toFinsupp.coeff) e.symm).trans
      (Finsupp.embDomain_apply_self _ _ _)
  · apply Finsupp.embDomain_of_notMem_range
    rintro ⟨n,hn⟩
    change -(i.val : ℤ) - n = j at hn
    omega

private def extractPoly (f : ℕ ↪ ℤ) (a : ℤ →₀ R) : R[X] :=
  Polynomial.ofFinsupp (.ofCoeff (Finsupp.comapDomain f a f.injective.injOn))

private theorem extract_coeff (f : ℕ ↪ ℤ) (a : ℤ →₀ R) (n : ℕ) :
    (extractPoly f a).coeff n = a (f n) := rfl

theorem trace_laurent_clear (F : Fin 3 → ℤ →₀ R) :
    ∃ n : ℕ, ∃ p : Fin 3 → R[X], ∀ i j, F i j = traceLaurentLeft p i (j+n) := by
  let n := Finset.univ.sup (fun i : Fin 3 => (F i).support.sup (fun j => (-j).toNat))
  let f : ℕ ↪ ℤ := ⟨fun a => (a : ℤ) - n, by intro a b h; dsimp at h; omega⟩
  refine ⟨n,fun i => extractPoly f (F i),?_⟩
  intro i j
  rw [trace_laurent_left]
  split
  · rw [extract_coeff,show f (j+n).toNat = j by change ((j+n).toNat : ℤ) - n = j; omega]
  · by_contra h
    have e : (-j).toNat ≤ n :=
      Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup (f := fun j : ℤ => (-j).toNat) (Finsupp.mem_support_iff.mpr h))
    omega


theorem trace_laurent_kernel (u v : Fin 3 → R[X]) :
    traceLaurentLeft u = traceLaurentRight v ↔
      ∃ c : R, u = traceLaurentConst c ∧ v = traceLaurentConst c := by
  constructor
  · intro h
    have eq (i : Fin 3) (j : ℤ) := DFunLike.congr_fun (congrFun h i) j
    have e : (u 0).coeff 0 = (v 0).coeff 0 := by
      simpa [trace_laurent_left,trace_laurent_right] using eq 0 0
    refine ⟨(u 0).coeff 0,?_,?_⟩
    · funext i
      apply Polynomial.ext
      intro n
      by_cases h₀ : i = 0 ∧ n = 0
      · obtain ⟨rfl,rfl⟩ := h₀
        simp [traceLaurentConst]
      have a := eq i n
      rw [trace_laurent_left,trace_laurent_right,if_pos (by omega),if_neg (by omega),
        Int.toNat_natCast] at a
      rw [a]
      by_cases hi : i = 0
      · simp [traceLaurentConst,hi,coeff_C,show n ≠ 0 by omega]
      · simp [traceLaurentConst,hi]
    · funext i
      apply Polynomial.ext
      intro n
      by_cases h₀ : i = 0 ∧ n = 0
      · obtain ⟨rfl,rfl⟩ := h₀
        simp [traceLaurentConst,e]
      have a := eq i (-(i.val : ℤ) - n)
      rw [trace_laurent_left,trace_laurent_right,if_neg (by omega),if_pos (by omega),
        sub_sub_cancel,Int.toNat_natCast] at a
      rw [← a]
      by_cases hi : i = 0
      · simp [traceLaurentConst,hi,coeff_C,show n ≠ 0 by omega]
      · simp [traceLaurentConst,hi]
  · rintro ⟨c,rfl,rfl⟩
    funext i
    apply Finsupp.ext
    intro j
    rw [trace_laurent_left,trace_laurent_right]
    by_cases hi : i = 0
    · subst i
      simp only [traceLaurentConst,if_true,coeff_C,Fin.val_zero,Nat.cast_zero,neg_zero]
      split_ifs <;> first | rfl | omega
    · simp [traceLaurentConst,hi]

theorem trace_laurent_coker (t : Fin 3 → ℤ →₀ R) (c : R) :
    t 2 (-1) = c ↔ ∃ u v, t = traceLaurentLeft u - traceLaurentRight v + traceLaurentGap c := by
  constructor
  · intro h
    refine ⟨fun i => extractPoly traceLaurentPos (t i),
      fun i => extractPoly (traceLaurentNeg i) (-(t i).erase 0),?_⟩
    funext i
    apply Finsupp.ext
    intro j
    simp only [Pi.add_apply,Pi.sub_apply,Finsupp.add_apply,Finsupp.sub_apply,
      trace_laurent_left,trace_laurent_right,extract_coeff,Finsupp.neg_apply]
    by_cases hj : 0 ≤ j
    · rw [if_pos hj,show traceLaurentPos j.toNat = j by change (j.toNat : ℤ) = j; omega]
      have gap : traceLaurentGap c i j = 0 := by
        by_cases hi : i = 2 <;> simp [traceLaurentGap,hi,Finsupp.single_apply,show (-1 : ℤ) ≠ j by omega]
      rw [gap,add_zero]
      split
      · have e : traceLaurentNeg i (-(i.val : ℤ) - j).toNat = 0 := by
          change -(i.val : ℤ) - ((-(i.val : ℤ) - j).toNat : ℤ) = 0
          omega
        rw [e,Finsupp.erase_same,neg_zero,sub_zero]
      · rw [sub_zero]
    · rw [if_neg hj]
      split
      · have e : traceLaurentNeg i (-(i.val : ℤ) - j).toNat = j := by
          change -(i.val : ℤ) - ((-(i.val : ℤ) - j).toNat : ℤ) = j
          omega
        rw [e,Finsupp.erase_ne (by omega),zero_sub,neg_neg]
        by_cases hi : i = 2
        · simp [traceLaurentGap,hi,Finsupp.single_apply,show (-1 : ℤ) ≠ j by omega]
        · simp [traceLaurentGap,hi]
      · have hi : i = 2 := by omega
        have ej : j = -1 := by omega
        subst i j
        simp [traceLaurentGap,h]
  · rintro ⟨u,v,rfl⟩
    simp [trace_laurent_left,trace_laurent_right,traceLaurentGap]

theorem trace_laurent_coker_sub (t : Fin 3 → ℤ →₀ R) (c : R) :
    t 2 (-1) = -c ↔ ∃ u v, t = traceLaurentLeft u - traceLaurentRight v - traceLaurentGap c := by
  have e : traceLaurentGap (-c) = -traceLaurentGap c := by
    funext i
    by_cases hi : i = 2 <;> simp [traceLaurentGap,hi]
  rw [trace_laurent_coker,e]
  simp only [sub_eq_add_neg]

end
end Q484.Crystal

