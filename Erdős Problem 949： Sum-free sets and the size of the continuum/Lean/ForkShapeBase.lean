import HistoryOrigin
import MarkerAPI
namespace E949.History
open E949.Ranked E949.Restriction.Padding
open scoped Classical
noncomputable section

variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α}
    {src : X.coord → I.coord} {side : I.coord → Option Bool}
    {x y p : I.coord → ℚ} {w : X.coord → ℚ} {ξ ζ η : I.coord}


/-- Two copies of a point of the initial space may share coordinates. -/
structure ForkSum (e f : Embedding I X src) (p : I.coord → ℚ) (w : X.coord → ℚ)
    (s : ℚ) : Prop where
  nonzero : s ≠ 0
  value : ∀ i, w i = s * (e.send p i + f.send p i)
  same : ∀ i, X.ht (e.f i) = X.ht (f.f i)
  bound : ∀ i a, e.f i ≠ f.f i → X.ht (e.f a) ≤ rank X.ht X.pair {e.f i,f.f i}

namespace ForkSum
variable {e f : Embedding I X src} {s : ℚ} (d : ForkSum e f p w s)
include d

theorem swap : ForkSum f e p w s where
  nonzero := d.nonzero
  value i := by rw [d.value,add_comm]
  same i := (d.same i).symm
  bound i a ne := by
    rw [← d.same, Finset.pair_comm]
    exact d.bound i a (Ne.symm ne)

theorem separated {i : I.coord} (ne : e.f i ≠ f.f i) : w (e.f i) = s * p i := by
  have outside : e.f i ∉ Set.range f.f := by
    rintro ⟨a,eq⟩
    have h := congrArg src eq
    rw [e.origin,f.origin] at h
    exact ne (h ▸ eq.symm)
  rw [d.value,e.labels.1,f.labels.2 _ _ outside,add_zero]

theorem fixed {i : I.coord} (h : e.f i = f.f i) :
    w (e.f i) = s * (p i + p i) := by
  rw [d.value,e.labels.1,h,f.labels.1]

theorem used {i : I.coord} (ne : p i ≠ 0) : w (e.f i) ≠ 0 := by
  by_cases eq : e.f i = f.f i
  · rw [d.fixed eq]
    exact mul_ne_zero d.nonzero (by intro h; exact ne (by linarith))
  · rw [d.separated eq]
    exact mul_ne_zero d.nonzero ne

theorem origin_of_used {i : X.coord} (ne : w i ≠ 0) :
    (i = e.f (src i) ∨ i = f.f (src i)) ∧ p (src i) ≠ 0 := by
  have test : ∀ g : Embedding I X src, g.send p i ≠ 0 →
      i = g.f (src i) ∧ p (src i) ≠ 0 := by
    intro g h
    have mem : i ∈ Set.range g.f := by
      by_contra hn
      exact h (g.labels.2 _ _ hn)
    obtain ⟨j,rfl⟩ := mem
    rw [g.origin]
    rw [g.labels.1] at h
    exact ⟨rfl,h⟩
  by_cases left : e.send p i = 0
  · have right : f.send p i ≠ 0 := by
      intro hr
      exact ne (by rw [d.value,left,hr,add_zero,mul_zero])
    obtain ⟨h,hp⟩ := test f right
    exact ⟨Or.inr h,hp⟩
  obtain ⟨h,hp⟩ := test e left
  exact ⟨Or.inl h,hp⟩

theorem height_le {b : α} (h : ∀ a, p a ≠ 0 → X.ht (e.f a) ≤ b) :
    height X.ht w ≤ b := by
  apply Finset.sup_le
  intro i hi
  obtain ⟨eq,hp⟩ := d.origin_of_used (mem_nz.mp hi)
  have low := h (src i) hp
  rcases eq with he|he
  · exact (congrArg X.ht he).le.trans low
  · exact (congrArg X.ht he).le.trans ((d.same _).ge.trans low)

theorem split {i : I.coord} (right : side i = some true) (pi : p i ≠ 0)
    (ne : e.f i ≠ f.f i) :
    SplitAt X src side w (e.f i) (f.f i) ∧
      height X.ht w ≤ rank X.ht X.pair {e.f i,f.f i} := by
  exact ⟨⟨ne,(e.origin i).trans (f.origin i).symm,by rw [e.origin,right],
    d.used pi,d.swap.used pi⟩,d.height_le (fun a _ => d.bound i a ne)⟩

theorem amplitudes {b : ℚ}
    (proj : ∀ i, side i = some true → p i = b*y i)
    (i : X.coord) (hi : side (src i) = some true) (wi : w i ≠ 0) :
    w i = 2*(s*b)*y (src i) ∨ (w i = s*b*y (src i) ∧
      ∃ k, SplitAt X src side w i k ∧ height X.ht w ≤ rank X.ht X.pair {i,k}) := by
  obtain ⟨eq,hp⟩ := d.origin_of_used wi
  generalize ha : src i = a at *
  rcases eq with h|h
  · subst i
    by_cases ne : e.f a = f.f a
    · left
      rw [d.fixed ne,proj _ hi]
      ring
    · exact Or.inr ⟨by rw [d.separated ne,proj _ hi,mul_assoc],
        f.f a,d.split hi hp ne⟩
  · subst i
    by_cases ne : f.f a = e.f a
    · left
      rw [d.swap.fixed ne,proj _ hi]
      ring
    · exact Or.inr ⟨by rw [d.swap.separated ne,proj _ hi,mul_assoc],
        e.f a,d.swap.split hi hp ne⟩

#print axioms amplitudes
end ForkSum
end
end E949.History

