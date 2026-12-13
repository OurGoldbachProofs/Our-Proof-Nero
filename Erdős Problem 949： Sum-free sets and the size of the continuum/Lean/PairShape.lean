import OriginalShapeBase
import HistoryPure

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p w z : Y.coord → ℚ} {t : X.coord → ℚ} {j : Y.coord} {u : X.coord}

variable {fold : Y.coord → X.coord} {v : X.coord → ℚ}

/-- Lift a mixed point along an exact old branch. This does not require
any information about the newly inserted endpoints in the target spectrum. -/
theorem Shape.lift (sh : Shape X src side ξ x y v) (e : Embedding X Y fold) :
    Shape Y (src ∘ fold) side ξ x y (e.send v) := by
  have nonzero : ∀ a, e.send v a ≠ 0 → v (fold a) ≠ 0 :=
    fun _ hn => by rwa [← e.supported_value hn]
  have split : ∀ i k, SplitAt X src side v i k →
      SplitAt Y (src ∘ fold) side (e.send v) (e.f i) (e.f k) := by
    rintro i k ⟨ne,same,right,vi,vk⟩
    exact ⟨fun he => ne (e.inj he),by simpa only [Function.comp_apply,e.origin] using same,
      by simpa only [Function.comp_apply,e.origin] using right,
      by rwa [e.labels.1],by rwa [e.labels.1]⟩
  have bound : ∀ i k, height X.ht v ≤ rank X.ht X.pair {i,k} →
      height Y.ht (e.send v) ≤ rank Y.ht Y.pair {e.f i,e.f k} := by
    intro i k high
    apply e.send_height_le
    intro a ha
    exact e.transfer_pair ((Finset.le_sup (f := X.ht) (mem_nz.mpr ha)).trans high)
  constructor
  · obtain ⟨k,hk,vk,high⟩ := sh.top
    exact ⟨e.f k,by simpa only [Function.comp_apply,e.origin] using hk,
      by rwa [e.labels.1],e.send_top (fun _ ha =>
        (Finset.le_sup (f := X.ht) (mem_nz.mpr ha)).trans high)⟩
  · obtain ⟨i,hi,si,vi,high⟩ := sh.axis
    refine ⟨e.f i,by simpa only [Function.comp_apply,e.origin] using hi,
      by simpa only [Function.comp_apply,e.origin] using si,by rwa [e.labels.1],?_⟩
    intro k sk vk
    have h := bound i (fold k) (high _ sk (nonzero _ vk))
    rwa [e.supported_index vk] at h
  · intro j sj vj
    obtain ⟨i,k,si,sk,vi,vk,cov⟩ := sh.cover (fold j) sj (nonzero j vj)
    have ne : i ≠ k := by intro he; rw [he,sk] at si; contradiction
    have h := e.transfer_closure ne cov
    rw [e.supported_index vj] at h
    exact ⟨e.f i,e.f k,by simpa only [Function.comp_apply,e.origin] using si,
      by simpa only [Function.comp_apply,e.origin] using sk,
      by rwa [e.labels.1],by rwa [e.labels.1],h⟩
  · obtain ⟨a,ha,coeff,old⟩ := sh.amplitude
    refine ⟨a,ha,?_,?_⟩
    · intro i si vi
      rcases coeff (fold i) si (nonzero _ vi) with h|⟨h,k,sp,high⟩
      · exact Or.inl ((e.supported_value vi).trans h)
      · have new := split _ _ sp
        have rankBound := bound _ _ high
        rw [e.supported_index vi] at new rankBound
        exact Or.inr ⟨(e.supported_value vi).trans h,e.f k,new,rankBound⟩
    · intro unsplit
      obtain ⟨b,pos,atLeft⟩ := old (fun i k sp => unsplit _ _ (split i k sp))
      exact ⟨b,pos,fun i si vi => (e.supported_value vi).trans (atLeft _ si (nonzero i vi))⟩

theorem shape_old_branch
    (shapes : ∀ v ∈ X.spectrum, Mixed (side ∘ src) v → Shape X src side ξ x y v)
    (L R : Embedding X Y fold)
    (hl : L.send = left) (hr : R.send = right)
    {u : Y.coord → ℚ} (old : u ∈ left '' X.spectrum ∪ right '' X.spectrum)
    (hm : Mixed (side ∘ src ∘ fold) u) :
    Shape Y (src ∘ fold) side ξ x y u := by
  rw [← hl,← hr] at old
  rcases old with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact (shapes _ ht ((mixed_relabel L.labels L.origin (side ∘ src) t).mp hm)).lift L
  · exact (shapes _ ht ((mixed_relabel R.labels R.origin (side ∘ src) t).mp hm)).lift R

#print axioms Shape.lift
#print axioms shape_old_branch
end E949.History
