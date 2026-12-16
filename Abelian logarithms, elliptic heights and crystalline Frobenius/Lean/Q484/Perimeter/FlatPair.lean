import Q484.Tensor.ProbeFlatModel

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

private def allLegsFin : ∀ i : Fin 2, Fintype (i ∈ (Set.univ : Set (Fin 2)) → ZMod 2) :=
  fun i => inferInstanceAs (Fintype (i ∈ (Set.univ : Set (Fin 2)) → ZMod 2))

private theorem price_of_all_legs (cost : ProbeGlobalCost)
    (x : Fin 2 → ℝ × ℝ) (I : Set (Fin 2)) (h : I = Set.univ)
    (d : ∀ i, Fintype (i ∈ I → ZMod 2)) :
    @cost (Fin 2) _ x (fun i => i ∈ I → ZMod 2) d (fullDiagonal I (ZMod 2)) =
    cost (Fin 2) x (fun i => i ∈ (Set.univ : Set (Fin 2)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) := by
  subst I
  have hd : d = allLegsFin :=
    Subsingleton.elim _ _
  rw [hd] <;> rfl

theorem flatPair {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (ord : (probeEuclideanTarget F.cost).ordinary) (a b : ℝ × ℝ) :
    Δ {a,b} = cartesianLength a b := by
  by_cases hab : a = b
  · subst b
    let x : Unit → ℝ × ℝ := fun _ => a
    have h := F.binary Unit x (fun i j _ => Subsingleton.elim _ _)
    rw [F.singleton Unit x _ _ (fullDiagonal_ne_zero _ _)] at h
    simpa [x, cartesianLength] using h.symm
  let x : Fin 2 → ℝ × ℝ := fun i => if i = 0 then a else b
  have hx : Function.Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [x, Ne.symm hab]
  have hr : Set.range x = {a,b} := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [x]
    · intro hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact ⟨0,rfl⟩
      · exact ⟨1, (Set.mem_singleton_iff.mp hy).symm⟩
  have he : (({0,1} : Finset (Fin 2)) : Set (Fin 2)) = Set.univ := by
    ext i
    fin_cases i <;> simp
  have hw := ord.wire x 0 1 (by decide)
  have hc := price_of_all_legs F.cost x _ he
    (fun i => inferInstanceAs (Fintype (i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)))
  rw [F.binary (Fin 2) x hx, hr] at hc
  exact hc.symm.trans hw

end Q484.Perimeter

