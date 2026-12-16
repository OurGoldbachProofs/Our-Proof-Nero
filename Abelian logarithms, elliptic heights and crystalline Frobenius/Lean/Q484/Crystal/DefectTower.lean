import Q484.Crystal.DefectSubadd

noncomputable section
namespace Q484.Crystal
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def overIntersection (C A : IntermediateField F K) (h : C ≤ A) :
    IntermediateField C K where
  carrier := A
  zero_mem' := A.zero_mem
  one_mem' := A.one_mem
  add_mem' := fun hx hy => A.add_mem hx hy
  mul_mem' := fun hx hy => A.mul_mem hx hy
  inv_mem' := fun _ hx => A.inv_mem hx
  algebraMap_mem' := fun x => h x.property

private theorem overIntersection_sup (C A B : IntermediateField F K)
    (ha : C ≤ A) (hb : C ≤ B) :
    (overIntersection C A ha ⊔ overIntersection C B hb).restrictScalars F = A ⊔ B := by
  let T := overIntersection C (A ⊔ B) (ha.trans le_sup_left)
  have ht : overIntersection C A ha ⊔ overIntersection C B hb ≤ T :=
    sup_le (fun _ hx => (show A ≤ A ⊔ B from le_sup_left) hx)
      (fun _ hx => (show B ≤ A ⊔ B from le_sup_right) hx)
  apply le_antisymm
  · exact fun _ hx => ht hx
  · have hl : overIntersection C A ha ≤ overIntersection C A ha ⊔ overIntersection C B hb :=
      le_sup_left
    have hr : overIntersection C B hb ≤ overIntersection C A ha ⊔ overIntersection C B hb :=
      le_sup_right
    exact sup_le (fun _ hx => hl hx) (fun _ hx => hr hx)

private theorem tower_restrict (C : IntermediateField F K) (T : IntermediateField C K) :
    Algebra.trdeg F (T.restrictScalars F) = Algebra.trdeg F C + Algebra.trdeg C T := by
  exact defect_trdeg_add F C T

theorem defect_tower (F : Type) {K : Type} [Field F] [Field K] [Algebra F K]
    (A B : IntermediateField F K) :
    Algebra.trdeg F ↥(A ⊔ B) + Algebra.trdeg F ↥(A ⊓ B) ≤
      Algebra.trdeg F A + Algebra.trdeg F B := by
  let C := A ⊓ B
  let U := overIntersection C A inf_le_left
  let V := overIntersection C B inf_le_right
  have hsup : (U ⊔ V).restrictScalars F = A ⊔ B :=
    overIntersection_sup C A B inf_le_left inf_le_right
  have hu : U.restrictScalars F = A := by ext; rfl
  have hv : V.restrictScalars F = B := by ext; rfl
  have h₁ := tower_restrict C U
  have h₂ := tower_restrict C V
  have h₃ := tower_restrict C (U ⊔ V)
  rw [hu] at h₁
  rw [hv] at h₂
  rw [hsup] at h₃
  rw [h₁, h₂, h₃]
  calc
    _ ≤ (Algebra.trdeg F C + (Algebra.trdeg C U + Algebra.trdeg C V)) +
        Algebra.trdeg F C := add_le_add (add_le_add le_rfl (defect_subadd C U V)) le_rfl
    _ = _ := by ac_rfl

end Q484.Crystal
