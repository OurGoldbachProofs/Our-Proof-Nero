import Q484.Tensor.ProbeNormalSelector

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical
noncomputable section

variable {S T : Type}

private def selectorFibers (f : S ≃ T) (j : T) :
    (j ∈ (Set.univ : Set T) → ZMod 2) ≃
      incidenceBasis f (fun i => i ∈ (Set.univ : Set S) → ZMod 2) j where
  toFun x _ _ := x (Set.mem_univ j)
  invFun y _ := y ⟨f.symm j, f.apply_symm_apply j⟩ (Set.mem_univ _)
  left_inv _ := rfl
  right_inv y := by
    funext i h
    have hi : (⟨f.symm j, f.apply_symm_apply j⟩ : {i // f i = j}) = i :=
      Subtype.ext (f.injective ((f.apply_symm_apply j).trans i.property.symm))
    exact congrArg (fun k : {i // f i = j} => y k (Set.mem_univ _)) hi

variable [Fintype S] [Fintype T] {cost : ProbeGlobalCost} {t : ℝ}

theorem probeSelectorEquiv (f : S ≃ T) (x : T → ℝ × ℝ)
    {Q : OrdinarySystem T} (normal : ProbeNormal cost x Q t) :
    cost T x (fun j => j ∈ (Set.univ : Set T) → ZMod 2) (fullDiagonal Set.univ (ZMod 2)) =
    cost S (fun i => x (f i)) (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) := by
  rw [normal.value _ _ (fullDiagonal_ne_zero _ _),
    normal.placed f _ _ (fullDiagonal_ne_zero _ _)]
  apply congrArg (fun a => t * (Real.log a / Real.log 2))
  refine Eq.trans ?_ (Q.relabel (D := fun j => j ∈ (Set.univ : Set T) → ZMod 2)
    (E := incidenceBasis f (fun i => i ∈ (Set.univ : Set S) → ZMod 2))
    (selectorFibers f) (incidenceTensor f (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2))))
  apply congrArg (Q.value (fun j => j ∈ (Set.univ : Set T) → ZMod 2))
  funext z
  change fullDiagonal Set.univ (ZMod 2) z =
    fullDiagonal (Set.univ : Set S) (ZMod 2) (fun i _ => z (f i) (Set.mem_univ _))
  have h : (∃ a : ZMod 2, ∀ j (hj : j ∈ (Set.univ : Set T)), z j hj = a) ↔
      (∃ a : ZMod 2, ∀ i (_ : i ∈ (Set.univ : Set S)), z (f i) (Set.mem_univ _) = a) := by
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,fun i _ => ha (f i) (Set.mem_univ _)⟩
    · rintro ⟨a,ha⟩
      refine ⟨a,?_⟩
      intro j hj
      obtain ⟨i,rfl⟩ := f.surjective j
      exact ha i (Set.mem_univ i)
  unfold fullDiagonal
  split
  · rename_i hleft
    exact (ite_eq_left (h.mp hleft)).symm
  · rename_i hleft
    exact (ite_eq_right (mt h.mpr hleft)).symm

theorem probeSelectorRange {r : ℕ} (e : S ↪ Fin r) [Fintype ↥(Set.range e)]
    (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ)
    {Q : OrdinarySystem ↥(Set.range e)} (hp : ∀ i, x (e i) = p i)
    (normal : ProbeNormal cost (fun i : ↥(Set.range e) => x i.val) Q t) :
    cost ↥(Set.range e) (fun j => x j.val)
      (fun j => j ∈ (Set.univ : Set ↥(Set.range e)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) =
    cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) := by
  rw [← show (fun i => x (e i)) = p from funext hp]
  exact probeSelectorEquiv (Equiv.ofInjective e e.injective) _ normal

end
end Q484.Tensor
