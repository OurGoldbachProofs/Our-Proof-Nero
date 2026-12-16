import Q484.Crystal.OrbitBound

namespace Q484.JointCrystal
open Q484.Crystal
noncomputable section
variable {ι κ : Type} {k : ℕ}

def pureColumn : Col ι κ → Prop
  | .log _ _ => False
  | .center _ => False
  | _ => True

def pureWord (w : Fin k → Col ι κ) : Prop := ∀ i, pureColumn (w i)

def pureSpace (K : Type) [Field K] (ι κ : Type) (k : ℕ) :
    Submodule K ((Fin k → Col ι κ) → K) where
  carrier := {y | ∀ i, ¬pureWord i → y i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi,hy i hi]
  smul_mem' := by
    intro c y hy i hi
    simp [hy i hi]

theorem mem_pureSpace (K : Type) [Field K] (y : (Fin k → Col ι κ) → K) :
    y ∈ pureSpace K ι κ k ↔ ∀ i, ¬pureWord i → y i = 0 := Iff.rfl

theorem unmarked_pure (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPower k (unmarkedColumns U V) ∈ pureSpace ℂ ι κ k := by
  intro w hw
  obtain ⟨i,hi⟩ := not_forall.mp hw
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  change unmarkedColumns U V (w i) = 0
  cases h : w i <;> simp [h,pureColumn,unmarkedColumns] at hi ⊢

variable [Fintype (Col ι κ)]
open scoped Classical

def projectMarks (ι κ : Type) [Fintype (Col ι κ)] (k : ℕ) :
    FrameTensor ι κ k →L[ℂ] FrameTensor ι κ k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x i => if pureWord i then 0 else x i
      map_add' := by intro x y; funext i; by_cases h : pureWord i <;> simp [h]
      map_smul' := by intro t x; funext i; by_cases h : pureWord i <;> simp [h] }

theorem ker_projectMarks :
    LinearMap.ker (projectMarks ι κ k).toLinearMap = pureSpace ℂ ι κ k := by
  ext y
  rw [LinearMap.mem_ker, mem_pureSpace]
  change (fun i => if pureWord i then (0:ℂ) else y i) = 0 ↔ _
  constructor
  · intro h i hi
    simpa [hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : pureWord i
    · simp [hi]
    · simp [hi,h i hi]

end
end Q484.JointCrystal
