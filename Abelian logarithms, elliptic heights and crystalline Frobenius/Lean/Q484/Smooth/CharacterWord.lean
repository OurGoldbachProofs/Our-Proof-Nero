import Mathlib

namespace Q484.Smooth

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup V] [Module ℂ V] [Monoid W]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]

theorem character_mixed_sum (f : MultilinearMap (RingHom.id ℂ) E V) (x v : ∀ i, E i) :
    (∑ s : Finset ι, (-1 : ℂ) ^ (Fintype.card ι - s.card) •
      f (s.piecewise (x + v) x)) = f v := by
  have h := f.map_add_univ (x + v) (-x)
  rw [add_right_comm, add_neg_cancel, zero_add] at h
  refine Eq.trans ?_ h.symm
  refine Finset.sum_congr rfl fun s _ => ?_
  let c := fun i : ι => if i ∉ s then (-1 : ℂ) else 1
  have hp : ∏ i, c i = (-1 : ℂ) ^ (Fintype.card ι - s.card) := by
    unfold c
    rw [← Finset.prod_filter]
    have he : Finset.univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
    rw [he, Finset.prod_const, Finset.card_compl]
  have hscale := f.map_smul_univ c (s.piecewise (x + v) x)
  simp only [RingHom.id_apply] at hscale
  rw [← hp, ← hscale]
  congr 1
  funext i
  by_cases hi : i ∈ s <;> simp [c, hi]

theorem character_mixed_missing (g : (ι → ℂ) → V) (i : ι)
    (hg : ∀ y z : ι → ℂ, (∀ j, j ≠ i → y j = z j) → g y = g z)
    (x v : ι → ℂ) :
    (∑ s : Finset ι, (-1 : ℂ) ^ (Fintype.card ι - s.card) •
      g (s.piecewise (x + v) x)) = 0 := by
  let t := (Finset.univ : Finset ι).erase i
  have hi : i ∉ t := Finset.notMem_erase _ _
  have hu : insert i t = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
  have hp : (insert i t).powerset = Finset.univ := by rw [hu, Finset.powerset_univ]
  rw [← hp, Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have his : i ∉ s := fun h => hi (Finset.mem_powerset.mp hs h)
  have he : g ((insert i s).piecewise (x + v) x) = g (s.piecewise (x + v) x) := by
    apply hg
    intro j hj
    by_cases h : j ∈ s <;> simp [h, hj]
  have hcard := Finset.card_le_univ (insert i s)
  rw [Finset.card_insert_of_notMem his] at hcard
  rw [he, Finset.card_insert_of_notMem his,
    show Fintype.card ι - s.card = Fintype.card ι - (s.card + 1) + 1 by omega,
    pow_succ]
  simp

theorem character_word (translated : V → W)
    (hzero : translated 0 = 1)
    (hadd : ∀ u v, translated (u + v) = translated u * translated v)
    (f : MultilinearMap (RingHom.id ℂ) E V) (x v : ∀ i, E i) :
    (Finset.univ.toList.map (fun s : Finset ι =>
      translated ((-1 : ℂ) ^ (Fintype.card ι - s.card) •
        f (s.piecewise (x + v) x)))).prod = translated (f v) := by
  let g := fun s : Finset ι => (-1 : ℂ) ^ (Fintype.card ι - s.card) •
    f (s.piecewise (x + v) x)
  have aux (l : List (Finset ι)) :
      (l.map (fun s => translated (g s))).prod = translated (l.map g).sum := by
    induction l with
    | nil => simp [hzero]
    | cons s l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, hadd, ih]
  refine (aux Finset.univ.toList).trans ?_
  rw [Finset.sum_map_toList]
  exact congrArg translated (character_mixed_sum f x v)

end Q484.Smooth
