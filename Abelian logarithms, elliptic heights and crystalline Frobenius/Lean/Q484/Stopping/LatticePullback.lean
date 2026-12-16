import Q484.Stopping.ModMovement

namespace Q484.Stopping

variable {κ : Type*} {l : ℕ}

def integralPullback (C : Submodule (ZMod l) (κ → ZMod l)) :
    Submodule ℤ (κ → ℤ) where
  carrier := {v | (fun i => (v i : ZMod l)) ∈ C}
  zero_mem' := by
    change (fun i => (((0 : κ → ℤ) i) : ZMod l)) ∈ C
    have hz : (fun i => (((0 : κ → ℤ) i) : ZMod l)) = 0 := by funext i; simp
    rw [hz]; exact C.zero_mem
  add_mem' := by
    intro x y hx hy
    have he : (fun i => ((x + y) i : ZMod l)) =
        (fun i => (x i : ZMod l)) + (fun i => (y i : ZMod l)) := by
      funext i; simp
    change (fun i => ((x + y) i : ZMod l)) ∈ C
    rw [he]; exact C.add_mem hx hy
  smul_mem' := by
    intro a x hx
    have he : (fun i => ((a • x) i : ZMod l)) =
        (a : ZMod l) • (fun i => (x i : ZMod l)) := by
      funext i; simp [smul_eq_mul]
    change (fun i => ((a • x) i : ZMod l)) ∈ C
    rw [he]; exact C.smul_mem (a : ZMod l) hx

theorem integralPullback_mem (C : Submodule (ZMod l) (κ → ZMod l)) (v : κ → ℤ) :
    v ∈ integralPullback C ↔ (fun i => (v i : ZMod l)) ∈ C := Iff.rfl

theorem integralPullback_multiple (C : Submodule (ZMod l) (κ → ZMod l)) (v : κ → ℤ) :
    (l : ℤ) • v ∈ integralPullback C := by
  rw [integralPullback_mem]
  have he : (fun i => (((l : ℤ) • v) i : ZMod l)) = 0 := by
    funext i; simp [smul_eq_mul]
  rw [he]
  exact C.zero_mem

theorem integralPullback_sup [Fintype κ] (F : Set (κ → ℤ))
    (W : Submodule ℤ (κ → ℤ))
    (hW : ∀ v : κ → ℤ, (∀ f ∈ F, ∑ i, f i * v i = 0) → v ∈ W)
    (C : Submodule (ZMod l) (κ → ZMod l)) (hs : reducedEquationLattice l F ⊔ C = ⊤) :
    W ⊔ integralPullback C = ⊤ := by
  apply top_unique
  intro v _
  have hv : (fun i => (v i : ZMod l)) ∈ reducedEquationLattice l F ⊔ C := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨_, ⟨w, hw, rfl⟩, y, hy, he⟩ := Submodule.mem_sup.mp hv
  refine Submodule.mem_sup.mpr ⟨w, hW w hw, v - w, ?_, by abel⟩
  rw [integralPullback_mem]
  have he' : (fun i => ((v - w) i : ZMod l)) = y := by
    funext i
    have hi := congrFun he i
    simp only [Pi.add_apply] at hi
    rw [Pi.sub_apply, Int.cast_sub, ← hi, add_sub_cancel_left]
  rw [he']
  exact hy

end Q484.Stopping

