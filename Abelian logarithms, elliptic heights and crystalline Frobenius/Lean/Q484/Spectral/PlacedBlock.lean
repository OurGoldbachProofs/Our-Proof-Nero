import Q484.Spectral.SystemIncidence

namespace Q484.Spectral
open scoped Classical
noncomputable section

variable {S I : Type} [Fintype S] [Fintype I] (p : I → S)
  (D : I → Type) [∀ i, Fintype (D i)] (J : Type) [Fintype J]

def duplicateBlock (s : S) (x : J × incidenceBasis p D s) :
    incidenceBasis p (fun i => J × D i) s := fun i => (x.1, x.2 i)

theorem duplicateBlock_read (hp : Function.Surjective p) (T : J → (∀ i, D i) → ℂ) :
    contractSites (incidenceMap p (fun i => J × D i) (duplicateBlock p D J))
      (incidenceTensor p (fun i => J × D i) (blockTensor T)) =
      blockTensor (fun j => incidenceTensor p D (T j)) := by
  refine (incidenceRestriction (E := fun s => J × incidenceBasis p D s) p
    (fun i => J × D i) (duplicateBlock p D J) (blockTensor T)).trans ?_
  funext x
  unfold blockTensor
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (∀ i : I, (x (p i)).1 = j) ↔ ∀ s, (x s).1 = j := by
    constructor
    · intro h s
      obtain ⟨i, rfl⟩ := hp s
      exact h i
    · exact fun h i => h (p i)
  change (if ∀ i : I, (x (p i)).1 = j then incidenceTensor p D (T j) (fun s => (x s).2)
    else 0) = _
  by_cases h : ∀ i : I, (x (p i)).1 = j
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]

theorem duplicateBlock_write (T : J → (∀ i, D i) → ℂ) :
    contractSites (fun s => (incidenceMap p (fun i => J × D i) (duplicateBlock p D J) s).transpose)
      (blockTensor (fun j => incidenceTensor p D (T j))) =
      incidenceTensor p (fun i => J × D i) (blockTensor T) := by
  funext x
  simp only [contractSites, incidenceTensor, blockTensor, Finset.mul_sum,
    Matrix.transpose_apply, incidenceMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  let y : ∀ s, J × incidenceBasis p D s := fun s => (j, fun i => (x s i).2)
  rw [Finset.sum_eq_single y]
  · have he : (∀ s, x s = duplicateBlock p D J s (y s)) ↔
        ∀ i, ((incidenceEquiv p (fun i => J × D i)).symm x i).1 = j := by
      constructor
      · intro h i
        exact congrArg Prod.fst (congrFun (h (p i)) ⟨i, rfl⟩)
      · intro h s
        funext i
        rcases i with ⟨i, rfl⟩
        exact Prod.ext (h i) rfl
    by_cases h : ∀ s, x s = duplicateBlock p D J s (y s)
    · rw [ite_eq_left (show ∀ s, (y s).1 = j from fun _ => rfl), ite_eq_left (he.mp h)]
      refine Eq.trans (congrArg (fun a : ℂ => a * T j ((incidenceEquiv p D).symm
        (fun i => (y i).2))) ?_) (one_mul _)
      exact Finset.prod_eq_one fun s _ => ite_eq_left (h s)
    · obtain ⟨s, hs⟩ := not_forall.mp h
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs), zero_mul,
        ite_eq_right (mt he.mpr h)]
  · intro z _ hz
    by_cases hj : ∀ s, (z s).1 = j
    · have hn : ¬ ∀ s, x s = duplicateBlock p D J s (z s) := by
        intro he
        apply hz
        funext s
        exact Prod.ext (hj s) (funext fun i => (congrArg Prod.snd (congrFun (he s) i)).symm)
      obtain ⟨s, hs⟩ := not_forall.mp hn
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs), zero_mul]
    · rw [ite_eq_right hj, mul_zero]
  · simp

theorem OrdinarySystem.placedBlock (G : OrdinarySystem S) (p : I → S)
    (hp : Function.Surjective p) (D : I → Type) [∀ i, Fintype (D i)]
    (J : Type) [Fintype J] (T : J → (∀ i, D i) → ℂ) :
    G.placed p (fun i => J × D i) (blockTensor T) = ∑ j, G.placed p D (T j) := by
  unfold OrdinarySystem.placed
  rw [← G.add (incidenceBasis p D) J (fun j => incidenceTensor p D (T j))]
  apply le_antisymm
  · rw [← duplicateBlock_write p D J T]
    exact G.mono _ _ _ _
  · rw [← duplicateBlock_read p D J hp T]
    exact G.mono _ _ _ _

end
end Q484.Spectral
