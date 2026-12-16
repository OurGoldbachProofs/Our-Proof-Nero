import Q484.Smooth.GlobalRegister
namespace Q484.Smooth
noncomputable section
open scoped Classical
variable {k₁ k₃ N : ℕ} (ι : Fin k₁ ↪ Fin k₃)

def activeEmbedding {β : Type} {d : ℕ} (e : Fin k₃ ≃ Fin k₁ × β × Fin d)
    (p : Fin k₁ → β × Fin d) : Fin k₁ ↪ Fin k₃ where
  toFun a := e.symm (a,p a)
  inj' := fun _ _ h => congrArg Prod.fst (e.symm.injective h)

abbrev activeRest := {x : Fin k₃ // x ∉ Set.range ι}

def activePick : Fin k₁ ⊕ activeRest ι ≃ Fin k₃ :=
  (Equiv.sumCongr (Equiv.ofInjective ι ι.injective) (Equiv.refl (activeRest ι))).trans
    (Equiv.sumCompl (fun k => k ∈ Set.range ι))

def activeGrid (N : ℕ) := registerSplit N (activePick ι)

def activeShift (u : Fin k₁ → ℤ) (j : Fin k₃) :=
  Sum.elim u (fun _ => 0) ((activePick ι).symm j)

variable (u : Fin k₁ → ℤ) (w : activeRest ι → Fin N) (x : Fin k₁ → Fin N)

@[simp] theorem activeShift_apply (i : Fin k₁) : activeShift ι u (ι i) = u i := by
  change activeShift ι u (activePick ι (.inl i)) = _
  simp [activeShift]

@[simp] theorem activeShift_rest (j : activeRest ι) : activeShift ι u j.val = 0 := by
  change activeShift ι u (activePick ι (.inr j)) = _
  simp [activeShift]

@[simp] theorem activeGrid_apply (i : Fin k₁) : activeGrid ι N (w,x) (ι i) = x i := by
  change activeGrid ι N (w,x) (activePick ι (.inl i)) = _
  simp [activeGrid,registerSplit]

@[simp] theorem activeGrid_rest (j : activeRest ι) : activeGrid ι N (w,x) j.val = w j := by
  change activeGrid ι N (w,x) (activePick ι (.inr j)) = _
  simp [activeGrid,registerSplit]

@[simp] theorem activeShift_neg : activeShift ι (-u) = -activeShift ι u := by
  funext j
  obtain ⟨i,rfl⟩ := (activePick ι).surjective j
  cases i <;> simp [activeShift]

theorem activeShift_sum :
    ∑ j, (activeShift ι u j).natAbs = ∑ i, (u i).natAbs := by
  rw [← Equiv.sum_comp (activePick ι) (fun j => (activeShift ι u j).natAbs),
    Fintype.sum_sum_type]
  simp [activeShift]

theorem activeShift_norm {m : ℕ} (hu : ∀ i, (u i).natAbs ≤ m) (j : Fin k₃) :
    ‖(activeShift ι u j : ℂ)‖ ≤ (m : ℝ) := by
  have h : (activeShift ι u j).natAbs ≤ m := by
    obtain ⟨a,rfl⟩ := (activePick ι).surjective j
    cases a with
    | inl i => simpa [activeShift] using hu i
    | inr i => simp [activeShift]
  simpa only [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] using
    (Nat.cast_le.mpr h : ((activeShift ι u j).natAbs : ℝ) ≤ (m : ℝ))

variable [NeZero N]

theorem activeGrid_inside (hx : x ∉ crossingRows N u) :
    activeGrid ι N (w,x) ∉ crossingRows N (activeShift ι u) := by
  intro h
  simp only [crossingRows,Finset.mem_filter,Finset.mem_univ,true_and] at h hx
  obtain ⟨j,hj⟩ := h
  by_cases hj' : j ∈ Set.range ι
  · obtain ⟨i,rfl⟩ := hj'
    rw [activeGrid_apply,activeShift_apply] at hj
    exact hx ⟨i,hj⟩
  · rw [activeShift_rest ι u ⟨j,hj'⟩] at hj
    have := (activeGrid ι N (w,x) j).isLt
    omega

theorem activeGrid_shift :
    shiftLetters N (activeShift ι u) (activeGrid ι N (w,x)) =
      activeGrid ι N (w,shiftLetters N u x) := by
  funext j
  change cyclicIndex (activeGrid ι N (w,x) j) (activeShift ι u j) = _
  by_cases hj : j ∈ Set.range ι
  · obtain ⟨i,rfl⟩ := hj
    rw [activeGrid_apply,activeShift_apply,activeGrid_apply]
    rfl
  · let a : activeRest ι := ⟨j,hj⟩
    change cyclicIndex (activeGrid ι N (w,x) a.val) (activeShift ι u a.val) =
      activeGrid ι N (w,shiftLetters N u x) a.val
    rw [activeGrid_rest,activeShift_rest,activeGrid_rest]
    apply Fin.ext
    change ((((w a).val : ℤ) + 0) % (N : ℤ)).toNat = (w a).val
    rw [add_zero,Int.emod_eq_of_lt (by omega) (by omega),Int.toNat_natCast]

end
end Q484.Smooth





