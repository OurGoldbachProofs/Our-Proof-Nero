import HistoryMixedNewSource

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

variable {I : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
  {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta : I.coord}


theorem mixed_centre_profile
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (initial : I.spectrum = initialSpectrum A B x y side)
    (gi : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    {p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}
    (mix : Mixed (side ∘ src) p)
    (copy : ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U) :
    side (src j) = some true ∧
    (∀ z, p z ≠ 0 → X.ht j < X.ht z → side (src z) = some true) ∧
    (∃ z, src z = xi ∧ p z ≠ 0 ∧ z ∈ active U) ∧
    (∀ u z, p u ≠ 0 → p z ≠ 0 → src u = src z → u = z) ∧
    (∃ b : ℚ, ∀ z, p z ≠ 0 → side (src z) = some true → p z = b * y (src z)) := by
  obtain ⟨e,k,ek,ep,eu,danger⟩ := copy
  let q := pull e.f p
  have read : ∀ z, p z ≠ 0 → e.f (src z) = z := by
    intro z hz
    exact send_origin e q z (by rw [show e.send q = p from ep]; exact hz)
  have value : ∀ z, p z ≠ 0 → q (src z) = p z := by
    intro z hz
    change p (e.f (src z)) = _
    rw [read z hz]
  have m : Mixed side q := by
    obtain ⟨⟨u,su,pu⟩,⟨v,sv,pv⟩⟩ := mix
    exact ⟨⟨src u,su,by rwa [value u pu]⟩, ⟨src v,sv,by rwa [value v pv]⟩⟩
  obtain ⟨sk,ax,_,⟨scale,ns,hx⟩,⟨b,_,hb⟩,_,allX⟩ :=
    g.mixed_centre initial gi cross danger m
  have activeImage : active U = (active (pull e.f '' U)).image e.f := by
    have h := e.labels.active_image (pull e.f '' U)
    rw [eu] at h
    exact h
  refine ⟨?_,?_,?_,?_,b,?_⟩
  · rwa [← ek,e.origin]
  · intro z hz hzHigh
    have strict : I.ht k < I.ht (src z) := by
      by_contra! bad
      have hle := (e.branch.order _ (Set.mem_univ _) _ (Set.mem_univ _)).mp bad
      rw [read z hz,ek] at hle
      exact hzHigh.not_ge hle
    cases hs : side (src z) with
    | none =>
      have mem : src z ∈ rootCoords side := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩
      have lowXi := (ht_le_rank I.ht I.pair mem).trans g.lowRoot.le
      have lowK := (ht_le_rank I.ht I.pair ax).trans danger.2.1.le
      exact (strict.not_ge (lowXi.trans lowK)).elim
    | some b =>
      cases b with
      | true => rfl
      | false =>
        have nx : x (src z) ≠ 0 := by
          intro h0
          have eq := hx (src z) hs
          change q (src z) = _ at eq
          rw [value z hz,h0,mul_zero] at eq
          exact hz eq
        have lowK := (ht_le_rank I.ht I.pair (allX _ hs nx)).trans danger.2.1.le
        exact (strict.not_ge lowK).elim
  · refine ⟨e.f xi,e.origin _,?_,?_⟩
    · change pull e.f p xi ≠ 0
      rw [hx xi g.left]
      exact mul_ne_zero ns g.useLeft
    · rw [activeImage]
      exact Finset.mem_image.mpr ⟨xi,ax,rfl⟩
  · intro u z hu hz eq
    exact (read u hu).symm.trans ((congrArg e.f eq).trans (read z hz))
  · intro z hz sz
    exact (value z hz).symm.trans (hb _ sz)

#print axioms mixed_centre_profile
end E949.History
