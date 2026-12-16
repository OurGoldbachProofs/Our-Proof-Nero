import Q484.CrystalFull.ManyRead
namespace Q484.CrystalFull
open Q484.Crystal
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]

def intWord (z : Fin 5 → ℤ) : Frame ℤ :=
  let U (t : ℤ) : Frame ℤ := !![1,t;0,1]
  let L (t : ℤ) : Frame ℤ := !![1,0;t,1]
  U (z 0) * L (z 1) * U (z 2) * L (z 3) * U (z 4)

theorem intWord_cast {R : Type} [Field R] (z : Fin 5 → ℤ) (i j : Fin 2) :
    (intWord z i j : R) = fiveShears (fun t => (z t : R)) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [intWord,fiveShears,upperShear,lowerShear,Matrix.mul_apply,Fin.sum_univ_two]

def wholeBlock {R : Type} [CommRing R] (U : Option σ → Frame R) (i j : Letter σ) : R :=
  ∑ k : Fin 2, if j = (i.1,i.2.1,k) then U i.1 k i.2.2 else 0

def wordBlock {R : Type} [CommRing R] {h : ℕ} (U : Option σ → Frame R)
    (i j : Words σ h) : R := ∏ t, wholeBlock U (i t) (j t)

def oneFactor {R : Type} [CommRing R] (s : σ) (A : Frame R) (t : Option σ) :=
  if t = some s then A else (1 : Frame R)

theorem block_cast {R : Type} [Field R] {h : ℕ} (s : σ) (z : Fin 5 → ℤ) (i j : Words σ h) :
    (wordBlock (R := ℤ) (oneFactor s (intWord z)) i j : R) =
      wordBlock (oneFactor s (fiveShears (fun r => (z r : R)))) i j := by
  unfold wordBlock
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro t _
  unfold wholeBlock
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split
  · unfold oneFactor
    split
    · exact intWord_cast _ _ _
    · simp [Matrix.one_apply]
  · exact Int.cast_zero

theorem entry_action (F : Frame ℂ) (A : σ → Frame ℂ) (s : σ) (B : Frame ℂ)
    (i : Letter σ) :
    pairEntry F (Function.update A s (A s * B)) i =
      ∑ j, wholeBlock (oneFactor s B) i j * pairEntry F A j := by
  simp only [wholeBlock, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq', Finset.mem_univ,if_true]
  rcases i with ⟨_|r,u,v⟩
  · simp [pairEntry,oneFactor,Matrix.one_apply]
  · by_cases hr : r = s
    · subst r
      simp [pairEntry,oneFactor,Matrix.mul_apply,mul_comm]
    · simp [pairEntry,oneFactor,hr,Matrix.one_apply,Function.update_of_ne]

theorem word_action (h : ℕ) (F : Frame ℂ) (A : σ → Frame ℂ) (s : σ) (z : Fin 5 → ℤ) :
    pairColumn h F (Function.update A s (A s * fiveShears (fun t => (z t : ℂ)))) =
      fun i => ∑ j, (wordBlock (R := ℤ) (oneFactor s (intWord z)) i j : ℂ) * pairColumn h F A j := by
  funext i
  simp only [block_cast]
  simp only [pairColumn,entry_action,wordBlock,Fintype.prod_sum,
    Finset.prod_mul_distrib]

end
end Q484.CrystalFull

