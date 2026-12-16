import Mathlib

namespace Q473Plus.Surface
open scoped commutatorElement

variable {G : Type*} [Group G]

private theorem centralFactors (a b z w : G) (hz : z ∈ Subgroup.center G)
    (hw : w ∈ Subgroup.center G) : ⁅a*z,b*w⁆ = ⁅a,b⁆ := by
  have prod (x y c d : G) (hc : c ∈ Subgroup.center G) :
      (x*c)*(y*d) = (x*y)*(c*d) := by
    rw [← mul_assoc,mul_assoc x c y,← Subgroup.mem_center_iff.mp hc y]
    simp only [mul_assoc]
  suffices ⁅a*z,b*w⁆ * ((b*w)*(a*z)) = ⁅a,b⁆ * ((b*w)*(a*z)) from mul_right_cancel this
  calc
    ⁅a*z,b*w⁆ * ((b*w)*(a*z)) = (a*z)*(b*w) := by
      rw [commutatorElement_def]
      group
    _ = (a*b)*(z*w) := prod _ _ _ _ hz
    _ = ⁅a,b⁆ * ((b*w)*(a*z)) := by
      rw [prod b a w z hw,Subgroup.mem_center_iff.mp hz w,commutatorElement_def]
      group

/-- The bounds allow an intermediate subgroup as well as the full central extension. -/
theorem central_commutator {B H : Subgroup G} (base : B ≤ H)
    (upper : H ≤ B ⊔ Subgroup.center G) : ⁅H,H⁆ = ⁅B,B⁆ := by
  refine le_antisymm (Subgroup.commutator_le.mpr ?_) (Subgroup.commutator_mono base base)
  intro x hx y hy
  obtain ⟨a,ha,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (upper hx)
  obtain ⟨b,hb,w,hw,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (upper hy)
  rw [centralFactors a b z w hz hw]
  exact Subgroup.commutator_mem_commutator ha hb

variable [TopologicalSpace G] [IsTopologicalGroup G]

noncomputable def closedLayer (B : Subgroup G) : ℕ → Subgroup G
  | 0 => B
  | n+1 => (⁅closedLayer B n,closedLayer B n⁆ : Subgroup G).topologicalClosure

theorem central_closed_layers {B H : Subgroup G} (base : B ≤ H)
    (upper : H ≤ B ⊔ Subgroup.center G) (n : ℕ) :
    closedLayer H (n+1) = closedLayer B (n+1) := by
  induction n with
  | zero => simp only [closedLayer,central_commutator base upper]
  | succ n ih =>
    change (⁅closedLayer H (n+1),closedLayer H (n+1)⁆ : Subgroup G).topologicalClosure =
      (⁅closedLayer B (n+1),closedLayer B (n+1)⁆ : Subgroup G).topologicalClosure
    rw [ih]

theorem central_sup_closed_layers (B Z : Subgroup G) (hz : Z ≤ Subgroup.center G)
    (h : ℕ) (hh : 0 < h) :
    closedLayer (B ⊔ Z) h = closedLayer B h := by
  cases h with
  | zero => omega
  | succ n => exact central_closed_layers le_sup_left (sup_le_sup le_rfl hz) n

/-- Intersecting the enlarged subgroup with any open subgroup containing B
preserves the positive closed derived layers. -/
theorem central_open_intersection (B Z U : Subgroup G) (hz : Z ≤ Subgroup.center G)
    (hb : B ≤ U) (op : IsOpen (U : Set G)) (enlarged : IsOpen ((B ⊔ Z : Subgroup G) : Set G)) :
    IsOpen (((B ⊔ Z) ⊓ U : Subgroup G) : Set G) ∧
      ∀ n, closedLayer ((B ⊔ Z) ⊓ U) (n+1) = closedLayer B (n+1) := by
  refine ⟨enlarged.inter op,?_⟩
  exact central_closed_layers (le_inf le_sup_left hb)
    (inf_le_left.trans (sup_le_sup le_rfl hz))

/-- Version for towers supplied with their successor equations. -/
theorem central_towers (B H : ℕ → Subgroup G) (base : B 0 ≤ H 0)
    (upper : H 0 ≤ B 0 ⊔ Subgroup.center G)
    (bstep : ∀ n, B (n+1) = (⁅B n,B n⁆ : Subgroup G).topologicalClosure)
    (hstep : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup G).topologicalClosure)
    (n : ℕ) : H (n+1) = B (n+1) := by
  induction n with
  | zero => rw [hstep,bstep,central_commutator base upper]
  | succ n ih => rw [hstep (n+1),bstep (n+1),ih]

end Q473Plus.Surface

