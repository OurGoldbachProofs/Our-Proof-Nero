import HistoryPureInitial
import HistoryOrigin
import HistoryEmbeddingDanger

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α}
    {side : I.coord → Option Bool} {src : X.coord → I.coord}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {ξ η : I.coord}

def Embedding.pureEmbedding (e : Embedding I X src) (side : I.coord → Option Bool) :
    Embedding (pureFrame I side) (pureFrame X (side ∘ src)) src where
  f := e.f
  send := e.send
  labels := e.labels
  branch := ⟨e.branch.order,e.branch.comparison,e.branch.closure⟩
  origin := e.origin
  exactSpec p := and_congr (e.exactSpec p) (not_congr (mixed_relabel e.labels e.origin side p))

theorem return_bound (e : Embedding I X src)
    {U : Set (X.coord → ℚ)} (cu : e.send '' (pull e.f '' U) = U)
    (V : Set (I.coord → ℚ))
    (bound : V = pull e.f '' U ∨ (rank I.ht I.pair (active V) < I.ht ξ ∧ ξ ∈ active (pull e.f '' U))) :
    ∀ k, X.ht k ≤ rank X.ht X.pair (active (e.send '' V)) → X.ht k ≤ rank X.ht X.pair (active U) := by
  intro k hk
  rcases bound with eq|⟨small,large⟩
  · rw [eq,cu] at hk
    exact hk
  have lower : rank X.ht X.pair (active (e.send '' V)) < X.ht (e.f ξ) := by
    rw [e.labels.active_image]
    exact (e.branch.comparison ξ (Set.mem_univ _) _ (fun _ _ => Set.mem_univ _)).mp small
  have mem : e.f ξ ∈ active U := by
    have im : e.f ξ ∈ active (e.send '' (pull e.f '' U)) := by
      rw [e.labels.active_image]
      exact Finset.mem_image.mpr ⟨ξ,large,rfl⟩
    rwa [cu] at im
  exact (hk.trans lower.le).trans (ht_le_rank X.ht X.pair mem)

theorem located_return
    (g : InitialGeometry I.ht I.pair side A B x y ξ η)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (full I))
    (agree : ∀ u : I.coord → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (loc : Located I X src side) : PureReturn X (side ∘ src) := by
  intro p j U d pureP
  obtain ⟨z,t,a,b,hz,ht,diff⟩ := d.2.2.2.2.2.2.2
  by_cases mixed : ∃ w ∈ tests p U (z-t), Mixed (side ∘ src) w
  · obtain ⟨e,i,ij,cp,cu,orig⟩ := loc p j U d z t a b hz ht diff mixed
    have pureOrig : ¬ Mixed side (pull e.f p) := by
      intro h
      have h' := (mixed_relabel e.labels e.origin side _).mpr h
      rw [cp] at h'
      exact pureP h'
    obtain ⟨V,returned,bound⟩ := pure_initial_rank g spec agree good orig pureOrig
    refine ⟨e.send '' V,?_,?_⟩
    · have pushed : Danger (pureFrame X (side ∘ src)) (e.send (pull e.f p)) (e.f i)
          (e.send '' V) := (e.pureEmbedding side).push_danger returned
      rwa [cp,ij] at pushed
    · exact return_bound e cu V bound
  · exact ⟨U,pure_same _ d hz ht diff mixed,fun _ h => h⟩

#print axioms located_return
end E949.History
