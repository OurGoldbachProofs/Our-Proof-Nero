import HistoryPureNewFacts
import HistoryOrigin
import DangerCentre

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α}
    {source : X.coord → I.coord} {side : I.coord → Option Bool}
    {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ}
    {xi eta zeta : I.coord} {w : X.coord → ℚ}

theorem fork_nonzero_at (e f : Embedding I X source) {p : I.coord → ℚ}
    (i : I.coord) (hi : p i ≠ 0) : (e.send p + f.send p) (e.f i) ≠ 0 := by
  rw [Pi.add_apply,e.labels.1]
  by_cases h : e.f i ∈ Set.range f.f
  · obtain ⟨j,he⟩ := h
    have eq := congrArg source he
    rw [e.origin,f.origin] at eq
    rw [← he,f.labels.1,eq]
    exact fun z => hi (by linarith)
  · rwa [f.labels.2 p _ h,add_zero]

theorem fact_from_position
    (s : Seed I.ht I.pair I.closure side x y xi zeta)
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (marked : ∃ a, w a ≠ 0 ∧ source a = xi)
    (position : ∀ i, w i ≠ 0 → ∃ e : Embedding I X source,
      e.f (source i) = i ∧ w (e.f eta) ≠ 0 ∧ w (e.f xi) ≠ 0 ∧ w (e.f zeta) ≠ 0) :
    MixedFacts X source side xi w := by
  refine ⟨?_,marked,?_⟩
  · intro i hi si
    obtain ⟨e,he,we,_,_⟩ := position i hi
    refine ⟨e.f eta,we,by rw [e.origin,g.right],?_⟩
    have high : I.ht (source i) < I.ht eta :=
      (s.highRight _ si).trans_le (Finset.sup_le (fun j hj => g.top j (mem_nz.mp hj)))
    apply lt_of_not_ge
    intro bad
    exact high.not_ge ((e.branch.order eta (Set.mem_univ _) (source i) (Set.mem_univ _)).mpr
      (by rwa [he]))
  · intro i hi si
    obtain ⟨e,he,_,wx,wz⟩ := position i hi
    refine ⟨e.f xi,e.f zeta,wx,e.origin xi,wz,by rw [e.origin,s.right],?_⟩
    have ne : xi ≠ zeta := by
      intro a
      have l := s.left
      rw [a,s.right] at l
      contradiction
    have cov := (e.branch.closure xi (Set.mem_univ _) zeta (Set.mem_univ _)
      ne (source i) (Set.mem_univ _)).mp (s.coverage _ si)
    rwa [he] at cov

theorem origin_facts
    (s : Seed I.ht I.pair I.closure side x y xi zeta)
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (spec : I.spectrum = initialSpectrum A B x y side)
    (good : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    (origin : MixedOrigin I X source side w) :
    MixedFacts X source side xi w := by
  rcases origin with ⟨e,t,ht,m,rfl⟩|⟨e,f,p,j,U,hp,m,_,_,_,_,sign⟩
  · rw [spec] at ht
    have tx := (g.marked ht m).1
    obtain ⟨u,hu,_,sign⟩ := g.mixed_form ht m
    have key : ∀ i, side i = some true → y i ≠ 0 → e.send t (e.f i) ≠ 0 := by
      intro i si nz
      rw [e.labels.1]
      rcases sign with rfl|rfl
      · rwa [g.right_value hu i si]
      · rwa [Pi.neg_apply,neg_ne_zero,g.right_value hu i si]
    have wx : e.send t (e.f xi) ≠ 0 := by rwa [e.labels.1]
    apply fact_from_position s g ⟨_,wx,e.origin xi⟩
    intro i hi
    have mem : i ∈ Set.range e.f := by by_contra n; exact hi (e.labels.2 t i n)
    obtain ⟨k,rfl⟩ := mem
    exact ⟨e,by rw [e.origin],key eta g.right g.useRight,wx,key zeta s.right s.useRight⟩
  · obtain ⟨_,_,_,⟨a,an,aa⟩,⟨b,bn,bb⟩,_⟩ := g.mixed_centre spec good cross hp m
    have px : p xi ≠ 0 := by rw [aa xi s.left]; exact mul_ne_zero an s.useLeft
    have pz : p zeta ≠ 0 := by rw [bb zeta s.right]; exact mul_ne_zero bn s.useRight
    have pe : p eta ≠ 0 := by rw [bb eta g.right]; exact mul_ne_zero bn g.useRight
    have keep : ∀ i, p i ≠ 0 → w (e.f i) ≠ 0 ∧ w (f.f i) ≠ 0 := by
      intro i hi
      have le := fork_nonzero_at e f i hi
      have ri := fork_nonzero_at f e i hi
      rw [add_comm (f.send p)] at ri
      rcases sign with rfl|rfl
      · exact ⟨le,ri⟩
      · exact ⟨neg_ne_zero.mpr le,neg_ne_zero.mpr ri⟩
    apply fact_from_position s g ⟨_,(keep _ px).1,e.origin xi⟩
    intro i hi
    by_cases mem : i ∈ Set.range e.f
    · obtain ⟨z,rfl⟩ := mem
      exact ⟨e,by rw [e.origin],(keep _ pe).1,(keep _ px).1,(keep _ pz).1⟩
    · have other : i ∈ Set.range f.f := by
        by_contra n
        apply hi
        rcases sign with rfl|rfl <;> simp [e.labels.2 p i mem,f.labels.2 p i n]
      obtain ⟨z,rfl⟩ := other
      exact ⟨f,by rw [f.origin],(keep _ pe).2,(keep _ px).2,(keep _ pz).2⟩

#print axioms origin_facts
end E949.History
