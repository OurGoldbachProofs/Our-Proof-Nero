import Q484.Main.ProjectiveCoordinates

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main

namespace Q484.Tubes

theorem projectiveSum {ι : Type} [Fintype ι] {K : Type} [Field K]
    (j : ι) :
    ∃ (k : ℕ) (r : Fin k → ι),
      ∀ (y' : Spec (.of ℂ) ⟶ space ι K) (h : inChart y' j),
        (∑ i, ‖affineCoord y' j h i‖ ^ 2) =
          1 + ∑ a, ‖affineCoord y' j h (r a)‖ ^ 2 := by
  classical
  let s := (Finset.univ : Finset ι).erase j
  let e := (Fintype.equivFin ↥s).symm
  refine ⟨Fintype.card ↥s, fun a => (e a).val, ?_⟩
  intro y' h
  let f (i : ι) := ‖affineCoord y' j h i‖ ^ 2
  have hj : f j = 1 := by simp [f, affineCoord_self]
  have hs : (∑ a, f (e a).val) = ∑ i ∈ s, f i := by
    calc
      _ = ∑ b : ↥s, f b.val := Equiv.sum_comp e (fun b => f b.val)
      _ = _ := by
        have ha : (Finset.univ : Finset ↥s) = s.attach := by ext; simp
        rw [ha]
        exact Finset.sum_attach s f
  change (∑ i, f i) = 1 + ∑ a, f (e a).val
  rw [hs, ← hj]
  exact (Finset.add_sum_erase _ f (Finset.mem_univ j)).symm

end Q484.Tubes

