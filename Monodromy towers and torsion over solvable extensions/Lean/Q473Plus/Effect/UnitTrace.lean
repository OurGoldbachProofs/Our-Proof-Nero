import Q473Plus.Effect.UnitGram

namespace Q473Plus.Effect.Swap

variable {J K : Type} [Fintype J] [DecidableEq J] [Field K] (C : Coordinates J)

theorem diagonal_units
    (rowExists : ∀ t : C.units, ∃ y, C.block y = t.val.1 ∧ C.row y = t.val.2.1)
    (t u : C.units) (x : J) :
    ((standard C t : Matrix J J K) * (standard C u : Matrix J J K)) x x =
      if flipIndex t.val = u.val ∧ C.block x = u.val.1 ∧ C.row x = u.val.2.2
      then 1 else 0 := by
  let z := C.index u.val.1 u.val.2.1 (C.copy x)
  rw [Matrix.mul_apply, Finset.sum_eq_single z]
  · by_cases hx : C.block x = u.val.1 ∧ C.row x = u.val.2.2
    · obtain ⟨y, hy, hr⟩ := rowExists u
      have hz : C.block z = u.val.1 ∧ C.row z = u.val.2.1 ∧ C.copy z = C.copy x := by
        have hh := C.rectangular x y (hx.1.trans hy.symm)
        simpa [z, hx.1, hr] using hh
      have hrx : C.index u.val.1 u.val.2.2 (C.copy x) = x := by
        rw [← hx.1, ← hx.2, C.recover]
      simp only [standard, Matrix.of_apply, unitEntry, hz.1, hz.2.1, hz.2.2, hx.1, hx.2]
      have hiff : (u.val.1 = t.val.1 ∧ u.val.2.1 = t.val.2.2 ∧
          x = C.index t.val.1 t.val.2.1 (C.copy x)) ↔ flipIndex t.val = u.val := by
        constructor
        · rintro ⟨h₁,h₂,h₃⟩
          obtain ⟨a, ha, har⟩ := rowExists t
          have hh := (C.rectangular x a ((hx.1.trans h₁).trans ha.symm)).2.1
          rw [hx.1, h₁, har, ← h₃, hx.2] at hh
          exact Prod.ext h₁.symm (Prod.ext h₂.symm hh.symm)
        · intro hh
          have h₁ := congrArg Prod.fst hh
          have h₂ := congrArg (fun a => a.2.1) hh
          have h₃ := congrArg (fun a => a.2.2) hh
          simp only [flipIndex] at h₁ h₂ h₃
          exact ⟨h₁.symm, h₂.symm, by rw [h₁, h₃, hrx]⟩
      simp [hiff, z]
    · have hu : (standard C u : Matrix J J K) z x = 0 := by
        simp only [standard, Matrix.of_apply, unitEntry]
        exact ite_eq_right (fun h => hx ⟨h.1,h.2.1⟩)
      rw [hu, mul_zero, ite_eq_right (fun h => hx h.2)]
  · intro i _ hi
    have hn : (standard C u : Matrix J J K) i x = 0 := by
      simp [standard, unitEntry, show i ≠ C.index u.val.1 u.val.2.1 (C.copy x) from hi]
    rw [hn, mul_zero]
  · simp

theorem trace_units
    (closed : ∀ t ∈ C.units, flipIndex t ∈ C.units)
    (rowExists : ∀ t : C.units, ∃ y, C.block y = t.val.1 ∧ C.row y = t.val.2.1)
    (copies : ∀ u : C.units,
      (Finset.univ.filter fun x => C.block x = u.val.1 ∧ C.row x = u.val.2.2).card =
        C.mult u.val.1)
    (t u : C.units) :
    ((standard C t : Matrix J J K) * standard C u).trace = blockGram C closed t u := by
  simp only [Matrix.trace, Matrix.diag_apply, diagonal_units C rowExists,
    blockGram, Matrix.of_apply]
  by_cases h : flipUnit C closed t = u
  · have he : flipIndex t.val = u.val := congrArg Subtype.val h
    have hb := congrArg Prod.fst he
    simp only [flipIndex] at hb
    rw [ite_eq_left h, hb]
    simp only [he, true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, copies]
  · have he : flipIndex t.val ≠ u.val := fun eq => h (Subtype.ext eq)
    simp [h, he]

end Q473Plus.Effect.Swap
