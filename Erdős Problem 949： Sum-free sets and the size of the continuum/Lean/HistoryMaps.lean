import HistoryPadding

/-! Algebra of zero-padding embeddings between coordinate spaces. -/
namespace E949.Restriction
open E949.Ranked
open scoped Classical
variable {ι κ ν α : Type} {f : ι → κ} {send : (ι → ℚ) → (κ → ℚ)}
    {g : κ → ν} {sendNext : (κ → ℚ) → (ν → ℚ)}

def pull (f : ι → κ) (v : κ → ℚ) : ι → ℚ := fun i => v (f i)

theorem Relabels.retract (h : Relabels f send) (x) : pull f (send x) = x :=
  funext (h.1 x)

theorem Relabels.injective (h : Relabels f send) : Function.Injective send :=
  Function.LeftInverse.injective h.retract

theorem Relabels.restore (h : Relabels f send) {v} (hv : Supported (Set.range f) v) :
    send (pull f v) = v := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    exact h.1 _ i
  · exact (h.2 _ j hj).trans (hv j hj).symm

theorem Relabels.compose (h : Relabels f send) (hg : Relabels g sendNext) :
    Relabels (g ∘ f) (sendNext ∘ send) := by
  constructor
  · intro x i
    exact (hg.1 _ _).trans (h.1 x i)
  · intro x j outside
    by_cases hj : j ∈ Set.range g
    · obtain ⟨i,rfl⟩ := hj
      exact (hg.1 _ i).trans (h.2 x i (fun ⟨a,e⟩ => outside ⟨a,congrArg g e⟩))
    · exact hg.2 _ j hj

theorem Relabels.add (h : Relabels f send) (x y) : send (x+y) = send x + send y := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simp only [Pi.add_apply, h.1]
  · simp only [Pi.add_apply, h.2 _ j hj, add_zero]

theorem Relabels.neg (h : Relabels f send) (x) : send (-x) = - send x := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simp only [Pi.neg_apply, h.1]
  · simp only [Pi.neg_apply, h.2 _ j hj, neg_zero]

theorem Relabels.midpoint (h : Relabels f send) (x y) :
    send (mid x y) = mid (send x) (send y) := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    simp only [mid, h.1]
  · simp only [mid, h.2 _ j hj, add_zero, zero_div]

theorem pull_mix {p U x a} (f : ι → κ) (h : Mix p U x a) :
    Mix (pull f p) (pull f '' U) (pull f x) a := by
  induction h with
  | point => exact .point
  | offset hu => exact .offset ⟨_,hu,rfl⟩
  | pair _ _ ih ik => exact .pair ih ik

variable [Fintype ι] [Fintype κ]

theorem Relabels.nz_diff (h : Relabels f send) (x y) :
    nz (send x - send y) = (nz (x-y)).image f := by
  ext j
  rw [mem_nz, Finset.mem_image]
  constructor
  · intro ne
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨i,mem_nz.mpr (by simpa only [Pi.sub_apply,h.1] using ne),rfl⟩
    · exact False.elim (ne (by rw [Pi.sub_apply, h.2 _ j hj, h.2 _ j hj, sub_self]))
  · rintro ⟨i,hi,rfl⟩
    simpa only [Pi.sub_apply,h.1] using mem_nz.mp hi

theorem Relabels.active_image (h : Relabels f send) (U : Set (ι → ℚ)) :
    active (send '' U) = (active U).image f := by
  ext j
  rw [mem_active, Finset.mem_image]
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,hne⟩
    by_cases hj : j ∈ Set.range f
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨i,mem_active.mpr ⟨u,hu,by rwa [h.1] at hne⟩,rfl⟩
    · exact False.elim (hne (h.2 _ j hj))
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨u,hu,hne⟩ := mem_active.mp hi
    exact ⟨_,⟨u,hu,rfl⟩,by rwa [h.1]⟩

#print axioms Relabels.active_image
#print axioms pull_mix
end E949.Restriction


