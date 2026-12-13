import OriginalShape
import ForkShape
import HistoryPure

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {ξ ζ η : I.coord}
    {w p : X.coord → ℚ} {j : X.coord} {U : Set (X.coord → ℚ)}

theorem Original.shape (orig : Original I X src side w)
    (seed : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side) :
    Shape X src side ξ x y w := by
  obtain ⟨e,t,mem,mixed,rfl⟩ := orig
  exact e.original_shape seed g spec mem mixed

theorem MixedOrigin.shape (origin : MixedOrigin I X src side w)
    (seed : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨I,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j}) :
    Shape X src side ξ x y w :=
  origin.elim (fun orig => orig.shape seed g spec)
    (fun fork => fork.shape seed g spec good cross)

theorem Embedding.lifted_centre (e : Embedding I X src)
    (seed : Seed I.ht I.pair I.closure side x y ξ ζ)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨I,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    (lifted : LiftedDanger I X e.f e.send p j U)
    (mixed : Mixed (side ∘ src) p) :
    Centre X src side ξ y p j ∧
    ∀ a, side (src a) = none → p a ≠ 0 →
      ∃ i k, side (src i) = some false ∧ side (src k) = some true ∧
        p i ≠ 0 ∧ p k ≠ 0 ∧ a ∈ X.closure i k := by
  obtain ⟨k,hk,hp,_,danger⟩ := lifted
  have hm := (mixed_relabel e.labels e.origin side (pull e.f p)).mp (by rwa [hp])
  have centre := e.centre_of_mixed seed g spec good cross danger hm
  have cov := e.centre_cover seed g spec good cross danger hm
  rw [hp,hk] at centre
  rw [hp] at cov
  exact ⟨centre,cov⟩

theorem Embedding.lifted_scale (e : Embedding I X src)
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (⟨I,Set.univ⟩ : State α))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    (lifted : LiftedDanger I X e.f e.send p j U)
    (mixed : Mixed (side ∘ src) p) :
    ∃ a : ℚ, a ≠ 0 ∧
      (∀ k, side (src k) = some true → p k ≠ 0 → p k = a*y (src k)) ∧
      ∀ s, side s = some true → y s ≠ 0 → ∃ k, src k = s ∧ p k ≠ 0 := by
  obtain ⟨k,_,hp,_,danger⟩ := lifted
  have hm := (mixed_relabel e.labels e.origin side (pull e.f p)).mp (by rwa [hp])
  obtain ⟨_,_,_,_,⟨a,ha,right⟩,_,_⟩ := g.mixed_centre (X := I) spec good cross danger hm
  refine ⟨a,ha,?_,?_⟩
  · intro i hi ne
    have eq := e.supported_value (t := pull e.f p) (a := i) (by rwa [hp])
    rw [hp] at eq
    exact eq.trans (right _ hi)
  · intro i hi ne
    refine ⟨e.f i,e.origin i,?_⟩
    change pull e.f p i ≠ 0
    rw [right _ hi]
    exact mul_ne_zero ha ne

#print axioms Embedding.lifted_scale
#print axioms Original.shape
#print axioms MixedOrigin.shape
#print axioms Embedding.lifted_centre
end
end E949.History

