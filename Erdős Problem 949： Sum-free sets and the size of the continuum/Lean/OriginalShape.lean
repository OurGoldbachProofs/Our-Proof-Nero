import OriginalShapeBase
import HistorySeed
import DangerCentre

namespace E949.History.Embedding
open E949.Ranked E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
    {A B U : Set (I.coord → ℚ)} {x y q t : I.coord → ℚ} {ξ ζ η k : I.coord}

/-- An embedded initial point has every active root position covered by
the images of the two designated private positions. -/
theorem mark_cover (e : Embedding I X src)
    (s : Seed I.ht I.pair I.closure side x y ξ ζ)
    (left : t ξ ≠ 0) (right : t ζ ≠ 0) :
    ∀ a, side (src a) = none → e.send t a ≠ 0 →
      ∃ i j, side (src i) = some false ∧ side (src j) = some true ∧
        e.send t i ≠ 0 ∧ e.send t j ≠ 0 ∧ a ∈ X.closure i j := by
  intro a root ne
  have diff : ξ ≠ ζ := by
    intro he
    have hx := s.left
    rw [he,s.right] at hx
    contradiction
  refine ⟨e.f ξ,e.f ζ,by rw [e.origin]; exact s.left,
    by rw [e.origin]; exact s.right,by rwa [e.labels.1],by rwa [e.labels.1],?_⟩
  have mem := e.transfer_closure diff (s.coverage _ root)
  rwa [e.supported_index ne] at mem

theorem original_coefficients
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (mem : t ∈ initialSpectrum A B x y side) (mixed : Mixed side t) :
    ∃ a b : ℚ, a ≠ 0 ∧ 0 < b*a ∧
      (∀ i, side i = some true → t i = 2*a*y i) ∧
      (∀ i, side i = some false → t i = b*x i) := by
  obtain ⟨z,hz,ne,e⟩ := g.mixed_form mem mixed
  obtain ⟨b,hb⟩ := dyHull_mix.mp hz
  have low : ∀ i, side i = some false → z i = b*x i := by
    intro i hi
    exact hb.outside i (fun u hu => hu.1 i (by simp [hi]))
  have pos : 0 < b := by
    apply lt_of_le_of_ne hb.bounds.1
    intro he
    exact ne (by rw [low _ g.left,← he,zero_mul])
  rcases e with e | e
  · refine ⟨1/2,b,by norm_num,by positivity,?_,?_⟩
    · intro i hi
      rw [e,g.right_value hz i hi]
      ring
    · intro i hi
      rw [e,Pi.add_apply,g.ry i hi,zero_add,low i hi]
  · refine ⟨-(1/2),-b,by norm_num,by linarith,?_,?_⟩
    · intro i hi
      rw [e,Pi.neg_apply,g.right_value hz i hi]
      ring
    · intro i hi
      rw [e,Pi.neg_apply,Pi.add_apply,g.ry i hi,zero_add,low i hi,neg_mul]

theorem original_shape (e : Embedding I X src)
    (s : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (mem : t ∈ I.spectrum) (mixed : Mixed side t) :
    Shape X src side ξ x y (e.send t) := by
  rw [spec] at mem
  obtain ⟨a,b,ha,hpos,right,left⟩ := original_coefficients (I := I) g mem mixed
  obtain ⟨ne,_,bound⟩ := g.marked mem mixed
  have zeta : t ζ ≠ 0 := by
    rw [right _ s.right]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ha) s.useRight
  refine ⟨⟨e.f η,by rw [e.origin]; exact g.right,
    by rw [e.labels.1]; exact g.nonzero_eta mem mixed,e.send_top bound⟩,
    ⟨e.f ξ,e.origin ξ,by rw [e.origin]; exact s.left,by rwa [e.labels.1],?_⟩,
    e.mark_cover s ne zeta,⟨a,ha,?_,?_⟩⟩
  · intro j hj nz
    have B := e.send_height_le (t := t) (fun i _ => e.transfer_pair (s.pair _ hj i))
    rwa [e.supported_index nz] at B
  · intro i hi nz
    exact Or.inl ((e.supported_value nz).trans (right _ hi))
  · intro _
    exact ⟨b,hpos,fun i hi nz => (e.supported_value nz).trans (left _ hi)⟩

variable (e : Embedding I X src)
    (s : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨I,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    (danger : Danger I q k U) (mixed : Mixed side q)
include e s g spec good cross danger mixed

theorem centre_of_mixed : Centre X src side ξ y (e.send q) (e.f k) := by
  obtain ⟨hk,_,_,⟨a,ha,left⟩,⟨b,hb,right⟩,_,_⟩ :=
    g.mixed_centre (X := I) spec good cross danger mixed
  refine ⟨by rw [e.origin]; exact hk,e.unsplit_send _ _,
    ⟨e.f ξ,e.origin ξ,by rw [e.origin]; exact s.left,?_,?_⟩,
    ⟨b,hb,fun i hi nz => (e.supported_value nz).trans (right _ hi)⟩⟩
  · rw [e.labels.1,left _ s.left]
    exact mul_ne_zero ha s.useLeft
  · exact e.send_height_le fun i _ => e.transfer_pair (s.pair _ hk i)

theorem centre_cover :
    ∀ a, side (src a) = none → e.send q a ≠ 0 →
      ∃ i j, side (src i) = some false ∧ side (src j) = some true ∧
        e.send q i ≠ 0 ∧ e.send q j ≠ 0 ∧ a ∈ X.closure i j := by
  obtain ⟨_,_,_,⟨a,ha,left⟩,⟨b,hb,right⟩,_,_⟩ :=
    g.mixed_centre (X := I) spec good cross danger mixed
  apply e.mark_cover s
  · rw [left _ s.left]
    exact mul_ne_zero ha s.useLeft
  · rw [right _ s.right]
    exact mul_ne_zero hb s.useRight

#print axioms original_shape
#print axioms centre_of_mixed
#print axioms centre_cover
end
end E949.History.Embedding

