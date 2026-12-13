import GapsFixedPattern
import GapsFixedPower
import GapsFixedLayout
import GapsBase

namespace Gaps.Fixed
variable {K k B : ℕ} {rev dec : Bool} {R : ℝ} {e U : Fin K → ℕ}

theorem boundary_position {u v : Fin K} (huv : u.val / B < v.val / B) :
    ∃ x : Fin K, u ≤ x ∧ x < v ∧ u.val / B = x.val / B ∧ x.val / B < (x.val + 1) / B := by
  let T := Finset.univ.filter (fun i : Fin K => i.val / B = u.val / B)
  have hu : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  let x := T.max' ⟨u,hu⟩
  have hux : u ≤ x := Finset.le_max' T u hu
  have ex : x.val / B = u.val / B := (Finset.mem_filter.mp (Finset.max'_mem T ⟨u,hu⟩)).2
  have xv : x < v := by
    by_contra! n
    have := Nat.div_le_div_right (c := B) (Fin.le_def.mp n)
    omega
  refine ⟨x,hux,xv,ex.symm,?_⟩
  by_contra! n
  have l := Nat.div_le_div_right (c := B) (show x.val ≤ x.val + 1 by omega)
  let y : Fin K := ⟨x.val + 1,by omega⟩
  have hy : y ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change (x.val+1)/B = u.val/B
    omega⟩
  have ly : y ≤ x := Finset.le_max' T y hy
  change x.val + 1 ≤ x.val at ly
  omega

theorem pattern_of_window (hR : 1 < R) (dom : Dominates R e U)
    (lay : Layout B dec e) {f : Fin (k+1) → Fin K} (hf : StrictMono f)
    {a : ℕ} (p : Fin k)
    (early : ∀ i, i.val ≤ p.val → (f i).val / B = a)
    (late : ∀ i, p.val < i.val → a < (f i).val / B)
    {d : Fin k → ℕ} {π : Equiv.Perm (Fin k)} (order : HasOrder d π)
    (eq : ∀ j : Fin k, d (orient rev j) = U (f j.succ) - U (f j.castSucc)) :
    Pattern rev dec p π := by
  have increasing (j : Fin k) : f j.castSucc < f j.succ := hf (by exact Nat.lt_succ_self _)
  have compare (i j : Fin k) (x : Fin K)
      (lo : f j.castSucc ≤ x) (hi : x < f j.succ)
      (b : ∀ y, f i.castSucc ≤ y → y < f i.succ → e y < e x) :
      π (orient rev i) < π (orient rev j) := by
    rw [← order,eq,eq]
    have h := dom.larger _ _ _ _ x (increasing i) lo hi b
    have h' := lt_of_le_of_lt (le_mul_of_one_le_left (by positivity) hR.le) h
    exact_mod_cast h'
  have early_edge {i : Fin k} (ip : i < p) {y : Fin K}
      (lo : f i.castSucc ≤ y) (hi : y < f i.succ) :
      y.val / B = a ∧ y.val / B = (y.val+1)/B := by
    have h₁ := early i.castSucc (by simp; omega)
    have h₂ := early i.succ (by simp; omega)
    have h₃ := Nat.div_le_div_right (c := B) (Fin.le_def.mp lo)
    have h₄ := Nat.div_le_div_right (c := B) (show y.val+1 ≤ (f i.succ).val by omega)
    have h₅ := Nat.div_le_div_right (c := B) (show y.val ≤ y.val + 1 by omega)
    omega
  have late_edge {i : Fin k} (pi : p < i) {y : Fin K}
      (lo : f i.castSucc ≤ y) : a < y.val / B :=
    lt_of_lt_of_le (late i.castSucc (by simp; omega)) (Nat.div_le_div_right (Fin.le_def.mp lo))
  have ordered {i j : Fin k} (ij : i < j) : f i.succ ≤ f j.castSucc := hf.monotone (by exact ij)
  refine ⟨?_,?_,?_⟩
  · intro i ne
    have l := early p.castSucc (by simp)
    have r := late p.succ (by simp)
    obtain ⟨x,lo,hi,hx,nx⟩ := boundary_position (B := B) (u := f p.castSucc)
      (v := f p.succ) (by omega)
    apply compare i p x lo hi
    intro y yl yh
    rcases ne.lt_or_gt with ip|pi
    · exact lay.boundary y x (yh.trans_le ((ordered ip).trans lo))
        ((early_edge ip yl yh).1.trans (l.symm.trans hx)) nx
    · exact lay.earlier x y (by rw [← hx,l]; exact late_edge pi yl)
  · intro i j ip pj
    apply compare j i (f i.castSucc) le_rfl (increasing i)
    intro y yl _
    exact lay.earlier _ _ (by rw [early i.castSucc (by simp; omega)]; exact late_edge pj yl)
  · intro i j ij jp
    cases hdec : dec
    · simp only [Bool.false_eq_true,ite_false]
      apply compare i j (f j.castSucc) le_rfl (increasing j)
      intro y yl yh
      have a₁ := early_edge (ij.trans jp) yl yh
      have a₂ := early_edge jp le_rfl (increasing j)
      simpa [hdec] using lay.internal _ _ (yh.trans_le (ordered ij))
        (a₁.1.trans a₂.1.symm) a₂.2
    · simp only [ite_true]
      apply compare j i (f i.castSucc) le_rfl (increasing i)
      intro y yl yh
      have a₁ := early_edge (ij.trans jp) le_rfl (increasing i)
      have a₂ := early_edge jp yl yh
      simpa [hdec] using lay.internal _ _ ((increasing i).trans_le ((ordered ij).trans yl))
        (a₁.1.trans a₂.1.symm) a₂.2
#print axioms pattern_of_window
end Gaps.Fixed
