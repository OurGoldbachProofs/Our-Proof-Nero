import HistoryMixedNewGraph
import HistoryOrigin
import DangerCentre

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

variable {I : Frame α} {src : X.coord → I.coord} {side : I.coord → Option Bool}
  {A B : Set (I.coord → ℚ)} {x y : I.coord → ℚ} {xi eta : I.coord}


theorem send_origin (e : Embedding I X src) (p : I.coord → ℚ) (i : X.coord)
    (ne : e.send p i ≠ 0) : e.f (src i) = i := by
  have mem : i ∈ Set.range e.f := by by_contra h; exact ne (e.labels.2 p i h)
  obtain ⟨j,rfl⟩ := mem
  rw [e.origin]

theorem paired_send (e f : Embedding I X src) (p : I.coord → ℚ)
    {w : X.coord → ℚ} (sign : w = e.send p + f.send p ∨ w = -(e.send p + f.send p))
    (i : X.coord) (ne : w i ≠ 0) :
    (e.f (src i) = i ∨ f.f (src i) = i) ∧
    w (e.f (src i)) ≠ 0 ∧ w (f.f (src i)) ≠ 0 := by
  have mem : e.f (src i) = i ∨ f.f (src i) = i := by
    by_cases he : e.send p i = 0
    · right
      apply send_origin f p i
      intro hf
      apply ne
      rcases sign with rfl|rfl <;> simp [he,hf]
    · exact Or.inl (send_origin e p i he)
  have eq : w (e.f (src i)) = w (f.f (src i)) := by
    by_cases same : e.f (src i) = f.f (src i)
    · rw [same]
    have ez : e.send p (f.f (src i)) = 0 := by
      by_contra h
      have v := send_origin e p _ h
      rw [f.origin] at v
      exact same v
    have fz : f.send p (e.f (src i)) = 0 := by
      by_contra h
      have v := send_origin f p _ h
      rw [e.origin] at v
      exact same v.symm
    rcases sign with rfl|rfl <;> simp only [Pi.add_apply,Pi.neg_apply,ez,fz,e.labels.1,f.labels.1,zero_add,add_zero]
  refine ⟨mem,?_⟩
  rcases mem with h|h
  · rw [← eq,h]
    exact ⟨ne,ne⟩
  · rw [eq,h]
    exact ⟨ne,ne⟩

theorem same_mixed_height {w : X.coord → ℚ} (origin : MixedOrigin I X src side w)
    (i j : X.coord) (wi : w i ≠ 0) (wj : w j ≠ 0) (eq : src i = src j) :
    X.ht i = X.ht j := by
  rcases origin with ⟨e,p,_,_,rfl⟩|⟨e,f,p,_,_,_,_,_,_,height,_,sign⟩
  · have ei := send_origin e p _ wi
    have ej := send_origin e p _ wj
    rw [eq,ej] at ei
    rw [ei]
  · have atHeight : ∀ z, w z ≠ 0 → X.ht z = X.ht (e.f (src z)) := by
      intro z hz
      rcases (paired_send e f p sign z hz).1 with h|h
      · exact congrArg X.ht h.symm
      · exact (congrArg X.ht h.symm).trans (height _).symm
    exact (atHeight i wi).trans ((congrArg (fun a => X.ht (e.f a)) eq).trans (atHeight j wj).symm)

theorem mixed_unique_scale
    (g : InitialGeometry I.ht I.pair side A B x y xi eta)
    (initial : I.spectrum = initialSpectrum A B x y side)
    (gi : Good (full I))
    (cross : ∀ i, side i = some false → ∀ j, side j = some true →
      ∀ r, side r = none → I.ht r ≤ rank I.ht I.pair {i,j})
    {w : X.coord → ℚ} (origin : MixedOrigin I X src side w) :
    ∃ b : ℚ, ∀ i, w i ≠ 0 → side (src i) = some true → onlySource src w i →
      w i = b * y (src i) := by
  rcases origin with ⟨e,p,hp,m,rfl⟩|⟨e,f,p,j,U,hp,m,_,_,_,_,sign⟩
  · rw [initial] at hp
    obtain ⟨z,hz,_,sgn⟩ := g.mixed_form hp m
    have value : ∀ i, e.send p i ≠ 0 → e.send p i = p (src i) := by
      intro i hi
      have ev := e.labels.1 p (src i)
      rw [send_origin e p i hi] at ev
      exact ev
    rcases sgn with sg|sg
    · refine ⟨1,?_⟩
      intro i hi si _
      rw [value i hi,sg,g.right_value hz _ si,one_mul]
    · refine ⟨-1,?_⟩
      intro i hi si _
      rw [value i hi,sg,Pi.neg_apply,g.right_value hz _ si,neg_one_mul]
  · obtain ⟨_,_,_,_,⟨b,_,scale⟩,_⟩ := g.mixed_centre initial gi cross hp m
    have common : ∀ i, w i ≠ 0 → side (src i) = some true → onlySource src w i →
        (e.send p + f.send p) i = 2*b*y (src i) := by
      intro i hi si onlyI
      obtain ⟨_,he,hf⟩ := paired_send e f p sign i hi
      have ei := onlyI _ he (e.origin _)
      have fi := onlyI _ hf (f.origin _)
      have ve := e.labels.1 p (src i)
      have vf := f.labels.1 p (src i)
      rw [ei] at ve
      rw [fi] at vf
      rw [Pi.add_apply,ve,vf,scale _ si]
      ring
    rcases sign with sg|sg
    · refine ⟨2*b,?_⟩
      intro i hi si oi
      exact (congrFun sg i).trans (common i hi si oi)
    · refine ⟨-(2*b),?_⟩
      intro i hi si oi
      rw [sg,Pi.neg_apply,common i hi si oi,neg_mul]

#print axioms same_mixed_height
#print axioms mixed_unique_scale
end E949.History
