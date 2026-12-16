import Q484.Spectral.FlatCost

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor
open scoped Classical

/-- If the normalization of a finite placement vanishes, every nonzero
tensor placed there has cost zero, including the selector on two points. -/
theorem flatPositive {Δ : Set (ℝ × ℝ) → ℝ} (F : FlatCost Δ)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (t : Set (ℝ × ℝ)) (ht : t.Finite) (hn : t.Nontrivial) : 0 < Δ t := by
  obtain ⟨a,ha,b,hb,hab⟩ := hn
  let _ := ht.fintype
  let u : ↥t := ⟨a,ha⟩
  let v : ↥t := ⟨b,hb⟩
  let _ : Nontrivial ↥t := ⟨u, v, fun h => hab (congrArg Subtype.val h)⟩
  let p : ↥t → ℝ × ℝ := Subtype.val
  have hr : Set.range p = t := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact i.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  obtain ⟨Q,c,hc⟩ := F.normal ↥t p Subtype.val_injective
  have hs := hc.selector (F.binary ↥t p Subtype.val_injective)
  rw [hr] at hs
  rw [← hs]
  apply lt_of_le_of_ne hc.nonneg
  intro hzero
  let I : Set ↥t := {u,v}
  let _ : Nonempty ↥I := ⟨⟨u, by simp [I]⟩⟩
  have hi : Function.Injective (fun i : ↥I => p i.val) :=
    (show Function.Injective p from Subtype.val_injective).comp Subtype.val_injective
  have h := F.binary ↥I (fun i => p i.val) hi
  have he : Set.range (fun i : ↥I => p i.val) = p '' I := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  rw [hc.placed (fun i : ↥I => i.val) _ _ (fullDiagonal_ne_zero _ _),
    ← hzero, zero_mul, he, show I = {u,v} from rfl,
    Set.image_insert_eq, Set.image_singleton, pair] at h
  have hpos : 0 < cartesianLength a b := by
    unfold cartesianLength
    apply Real.sqrt_pos.mpr
    by_cases e : a.1 = b.1
    · have e' : a.2 ≠ b.2 := fun f => hab (Prod.ext e f)
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr e'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)
  exact hpos.ne h

end Q484.Perimeter
