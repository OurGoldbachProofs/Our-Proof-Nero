import HistoryMaps
import HistoryEmpty

namespace E949.Restriction.Padding
open E949.Ranked
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : State α}
    {f : X.data.coord → Y.data.coord}
    {send : (X.data.coord → ℚ) → (Y.data.coord → ℚ)}

/-- Initially every coordinate of X is live. The target may have any
additional ambient coordinates, initially inactive. -/
structure Extension (X Y : State α) (f : X.data.coord → Y.data.coord)
    (send : (X.data.coord → ℚ) → (Y.data.coord → ℚ)) : Prop where
  allLive : X.live = Set.univ
  injective : Function.Injective f
  labels : Relabels f send
  branch : Branch X.data Y.data X.live f
  live : Y.live = f '' X.live
  spec : Y.data.spectrum = send '' X.data.spectrum

theorem Extension.every (e : Extension X Y f send) (i) : i ∈ X.live := by
  rw [e.allLive]
  exact Set.mem_univ i

theorem Extension.range_eq (e : Extension X Y f send) : Y.live = Set.range f := by
  rw [e.live, e.allLive, Set.image_univ]

theorem Extension.saved (e : Extension X Y f send) :
    Carried Y.live Y.data.spectrum := by
  rw [e.spec, e.range_eq]
  rintro _ ⟨x,_,rfl⟩
  exact e.labels.2 x

theorem Extension.promote (e : Extension X Y f send) (good : Good X) : Good Y := by
  unfold Good MidRule
  rw [e.spec]
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,good.1 x hx,e.labels.neg x⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
    rw [← e.labels.add] at eq
    exact good.2.1 x hx y hy ((e.labels.injective eq) ▸ hz : x + y ∈ X.data.spectrum)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ trigger
    refine ⟨mid x y, good.2.2 x hx y hy ?_, e.labels.midpoint x y⟩
    by_contra! bound
    apply not_le_of_gt trigger
    unfold height
    apply Finset.sup_le
    intro i hi
    by_cases mem : i ∈ Set.range f
    · obtain ⟨j,rfl⟩ := mem
      by_contra! high
      rw [e.labels.nz_diff] at high
      have low := (e.branch.comparison j (e.every j) (nz (x-y))
        (fun k _ => e.every k)).mpr high
      have activeX : j ∈ nz x :=
        mem_nz.mpr (by simpa only [e.labels.1] using mem_nz.mp hi)
      exact (not_le_of_gt low) (le_trans (Finset.le_sup (f := X.data.ht) activeX) bound)
    · exact False.elim (mem_nz.mp hi (e.labels.2 _ i mem))

theorem Extension.pull_danger (e : Extension X Y f send) (good : Good X)
    {p j U} (danger : Danger Y.data p j U) :
    ∃ i, f i = j ∧ send (pull f p) = p ∧ send '' (pull f '' U) = U ∧
      Danger X.data (pull f p) i (pull f '' U) := by
  have gy := e.promote good
  obtain ⟨mark, center, offsets⟩ := danger.carried gy e.saved
  rw [e.range_eq] at mark center offsets
  obtain ⟨i,rfl⟩ := mark
  have cp := e.labels.restore center
  have cu : send '' (pull f '' U) = U := by
    ext u
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      rwa [e.labels.restore (offsets _ hv)]
    · intro hu
      exact ⟨_,⟨u,hu,rfl⟩,e.labels.restore (offsets _ hu)⟩
  obtain ⟨marked, low, nonempty, finite, tests, neg, dbl, x, y, a, b, hx, hy, hd⟩ := danger
  have back : ∀ z ∈ Y.data.spectrum, pull f z ∈ X.data.spectrum := by
    rw [e.spec]
    rintro _ ⟨z,hz,rfl⟩
    rwa [e.labels.retract]
  refine ⟨i,rfl,cp,cu,marked,?_,nonempty.image _,finite.image _,?_,?_,?_,
    pull f x, pull f y,a,b,pull_mix f hx,pull_mix f hy,back _ hd⟩
  · apply (e.branch.comparison i (e.every i) _ (fun k _ => e.every k)).mpr
    rwa [← e.labels.active_image, cu]
  · rintro _ ⟨u,hu,rfl⟩
    exact back _ (tests u hu)
  · intro hp
    apply neg
    rw [e.spec]
    exact ⟨_,hp,cp⟩
  · intro hp
    apply dbl
    rw [e.spec]
    exact ⟨_,hp,by rw [e.labels.add,cp]⟩

#print axioms Extension.promote
#print axioms Extension.pull_danger
end E949.Restriction.Padding
