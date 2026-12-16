import Q484.Spectral.SweepEvaluate

namespace Q484.Spectral
noncomputable section

variable {Edge : Type} {n : ℕ} (start stop : Edge → ℕ)
    (h : ∀ e, start e < stop e) (D : Edge → Type)

theorem sweepRead_old (i : Fin n)
    (x : frontierWords start stop D (i.val+1))
    (a : (e : nodeInputs stop i) → D e.val) (z : internalWords stop D i.val)
    (e : Edge) (he : start e ≤ i.val) :
    sweepRead start stop D (i.val+1) x (internalWordsStep stop i D (a,z)) e
        (Nat.le_succ_of_le he) =
      sweepRead start stop D i.val ((frontierWordsBefore start stop h i D).symm
        (a, (frontierWordsAfter start stop h i D x).2)) z e he := by
  unfold sweepRead
  by_cases ho : stop e ≤ i.val
  · rw [dite_eq_left (Nat.le_succ_of_le ho), dite_eq_left ho]
    exact internalWordsStep_old stop i D (a,z) ⟨e,ho⟩
  rw [dite_eq_right ho]
  by_cases hn : stop e = i.val + 1
  · rw [dite_eq_left hn.le, internalWordsStep_input stop i D (a,z) ⟨e,hn⟩]
    change a ⟨e,hn⟩ = (if hx : stop e = i.val + 1 then a ⟨e,hx⟩ else
      x ⟨e, Nat.le_succ_of_le he, by omega⟩)
    rw [dite_eq_left hn]
  · have hs : i.val + 1 < stop e := by omega
    rw [dite_eq_right (not_le.mpr hs)]
    change x ⟨e, Nat.le_succ_of_le he, hs⟩ =
      (if hx : stop e = i.val + 1 then a ⟨e,hx⟩ else x ⟨e,Nat.le_succ_of_le he,hs⟩)
    rw [dite_eq_right hn]

variable [Fintype Edge] [DecidableEq Edge] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]
    (V : ∀ i : Fin n, Matrix ((e : nodeOutputs start i) → D e.val)
      ((e : nodeInputs stop i) → D e.val) ℂ)

theorem sweep_recur (i : Fin n)
    (w : ∀ j : Fin (i.val+1), nodeDraw stop D (Fin.castLE i.isLt j)) :
    sweepContract (sweepFactors start stop D V (i.val+1) i.isLt) w =
      (sweepCarry (V i) (fun z =>
        (sweepContract (sweepFactors start stop D V i.val (Nat.le_of_lt i.isLt)) z).submatrix
          (frontierWordsBefore start stop h i D).symm id)
        ((fun j : Fin i.val => w j.castSucc), w (Fin.last i.val))).submatrix
          (frontierWordsAfter start stop h i D) id := by
  funext x y
  let t := (frontierWordsAfter start stop h i D x).2
  let w' : ∀ j : Fin i.val, nodeDraw stop D (Fin.castLE (Nat.le_of_lt i.isLt) j) :=
    fun j => w j.castSucc
  let r := w (Fin.last i.val)
  let F := sweepFactors start stop D V (i.val+1) i.isLt w x y
  let P := fun a => sweepFactors start stop D V i.val (Nat.le_of_lt i.isLt) w'
    ((frontierWordsBefore start stop h i D).symm (a,t)) y
  change (∑ z, ∏ j, F z j) =
    ∑ a, legSign r.2 a * V i (frontierWordsAfter start stop h i D x).1 (legPerm r.1 a) *
      (∑ z, ∏ j, P a z j)
  rw [← (internalWordsStep stop i D).sum_comp (fun z => ∏ j, F z j),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← (processedStep i.val).prod_comp (F (internalWordsStep stop i D (a,z))),
    Fintype.prod_option]
  apply congrArg₂ (· * ·)
  · have hin : (fun e : nodeInputs stop i =>
        internalWordsStep stop i D (a,z) ⟨e.val,e.property.le⟩) = a :=
      funext fun e => internalWordsStep_input stop i D (a,z) e
    have hout : (fun e : nodeOutputs start i =>
        sweepRead start stop D (i.val+1) x (internalWordsStep stop i D (a,z)) e.val
          e.property.le) = (frontierWordsAfter start stop h i D x).1 := by
      funext e
      have hs := h e.val
      rw [sweepRead, dite_eq_right (not_le.mpr (lt_of_eq_of_lt e.property.symm hs))]
      rfl
    exact congrArg₂ (fun b c => legSign r.2 b * V i c (legPerm r.1 b)) hin hout
  · refine Finset.prod_congr rfl fun j _ => ?_
    cases j with
    | none =>
      have he := funext fun e : frontier start stop 0 =>
        sweepRead_old start stop h D i x a z e.val (le_trans e.property.1 (Nat.zero_le _))
      exact congrArg (fun b => if b = y then (1 : ℂ) else 0) he
    | some j =>
      let k := Fin.castLE (Nat.le_of_lt i.isLt) j
      have he := funext fun e : nodeOutputs start k =>
        sweepRead_old start stop h D i x a z e.val
          (le_trans e.property.le (Nat.succ_le_of_lt j.isLt))
      have ha := funext fun e : nodeInputs stop k =>
        internalWordsStep_old stop i D (a,z)
          ⟨e.val, le_trans e.property.le (Nat.succ_le_of_lt j.isLt)⟩
      exact congrArg₂ (fun b c => legSign (w' j).2 b * V k c (legPerm (w' j).1 b)) ha he

end
end Q484.Spectral
