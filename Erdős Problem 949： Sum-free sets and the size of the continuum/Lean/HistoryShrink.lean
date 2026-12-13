import HistoryExtension

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]

def trimFrame (Y : State α) : Frame α where
  coord := ↥Y.live
  finite := inferInstance
  ht i := Y.data.ht i.val
  pair i j := Y.data.pair i.val j.val
  closure i j := Subtype.val ⁻¹' Y.data.closure i.val j.val
  spectrum := pull (Subtype.val : ↥Y.live → Y.data.coord) '' Y.data.spectrum

def keep (Y : State α) : (trimFrame Y).coord → Y.data.coord :=
  fun i : ↥Y.live => i.val

def extendZero (Y : State α) (x : (trimFrame Y).coord → ℚ) : Y.data.coord → ℚ :=
  fun a => if ha : a ∈ Y.live then x (⟨a,ha⟩ : ↥Y.live) else 0

theorem keep_inj (Y : State α) : Function.Injective (keep Y) :=
  fun _ _ h => Subtype.ext h

theorem keep_range (Y : State α) : Set.range (keep Y) = Y.live := by
  ext a
  constructor
  · rintro ⟨i,rfl⟩
    exact (show ↥Y.live from i).property
  · exact fun h => ⟨(⟨a,h⟩ : ↥Y.live),rfl⟩

theorem keep_labels (Y : State α) : Relabels (keep Y) (extendZero Y) := by
  constructor
  · intro x i
    change (if ha : keep Y i ∈ Y.live then x (⟨keep Y i,ha⟩ : ↥Y.live) else 0) = x i
    have hi : keep Y i ∈ Y.live := (show ↥Y.live from i).property
    rw [dite_eq_left hi]
    <;> rfl
  · intro x a h
    rw [keep_range] at h
    exact dite_eq_right h

theorem keep_rank (Y : State α) (D : Finset (trimFrame Y).coord) :
    rank Y.data.ht Y.data.pair (D.image (keep Y)) =
      rank (trimFrame Y).ht (trimFrame Y).pair D := by
  unfold rank
  simp only [Finset.sup_image, Function.comp_def, (keep_inj Y).eq_iff]
  <;> rfl

theorem keep_branch (Y : State α) :
    Branch (trimFrame Y) Y.data Set.univ (keep Y) where
  order _ _ _ _ := Iff.rfl
  comparison i _ D _ := by rw [keep_rank]; exact Iff.rfl
  closure _ _ _ _ _ _ _ := Iff.rfl

theorem trim_extension {Y : State α} (carried : Carried Y.live Y.data.spectrum) :
    Extension ⟨trimFrame Y,Set.univ⟩ Y (keep Y) (extendZero Y) := by
  refine ⟨rfl,keep_inj Y,keep_labels Y,keep_branch Y,?_,?_⟩
  · rw [Set.image_univ,keep_range]
  · change Y.data.spectrum = extendZero Y '' (pull (keep Y) '' Y.data.spectrum)
    have eq : ∀ x ∈ Y.data.spectrum, extendZero Y (pull (keep Y) x) = x := by
      intro x hx
      apply (keep_labels Y).restore
      rw [keep_range]
      exact carried x hx
    ext x
    constructor
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,eq x hx⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [eq y hy]

#print axioms trim_extension
end
end E949.Restriction.Padding

