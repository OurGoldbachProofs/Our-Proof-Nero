import HistoryOrigin

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α]
    {I X : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}

theorem no_mixed_support {ι : Type} (kind : ι → Option Bool) (w : ι → ℚ)
    (h : ¬ Mixed kind w) :
    clique (fun i j => together (kind i) (kind j)) w := by
  intro i j hi hj
  cases a : kind i with
  | none => exact Or.inl rfl
  | some a' =>
    cases b : kind j with
    | none => exact Or.inr (Or.inl rfl)
    | some b' =>
      cases a' <;> cases b'
      · exact Or.inr (Or.inr rfl)
      · exact False.elim (h ⟨⟨i,a,hi⟩,⟨j,b,hj⟩⟩)
      · exact False.elim (h ⟨⟨j,b,hj⟩,⟨i,a,hi⟩⟩)
      · exact Or.inr (Or.inr rfl)

theorem Located.mixed (loc : Located I X src side) {edge xi}
    (v : Valid X edge src (admissibleSources side xi)) (good : Good (full X))
    {p j U} (h : Danger X p j U) (m : Mixed (side ∘ src) p) :
    ∃ e : Embedding I X src, LiftedDanger I X e.f e.send p j U := by
  obtain ⟨x,y,a,b,hx,hy,hd⟩ := h.2.2.2.2.2.2.2
  apply loc p j U h x y a b hx hy hd
  by_contra no
  obtain ⟨hj,small,hu,_,hp,neg,_⟩ := h
  have pureTest : ∀ t ∈ tests p U (x-y),
      clique (fun i k => together (side (src i)) (side (src k))) t := by
    intro t ht
    exact no_mixed_support (side ∘ src) t (fun hm => no ⟨t,ht,hm⟩)
  have pure := (witness_graph X.ht X.pair good.2.2 good.1 good.2.1 hj small hu hp neg
    hx hy hd v.1 v.2).2.1 side (fun _ _ _ ha => ha.1) pureTest
  obtain ⟨⟨i,hi,pi⟩,⟨k,hk,pk⟩⟩ := m
  have sep := pure i k pi pk
  simp only [Function.comp_apply] at hi hk
  simp [together,hi,hk] at sep

#print axioms Located.mixed
end E949.History
