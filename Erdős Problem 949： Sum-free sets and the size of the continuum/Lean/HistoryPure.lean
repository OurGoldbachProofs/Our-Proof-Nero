import HistoryGeometry

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
variable {α ι ν : Type}

def pureFrame (X : Frame α) (kind : X.coord → Option Bool) : Frame α :=
  replaceSpectrum X (X.spectrum ∩ {u | ¬ Mixed kind u})

theorem pureFrame_spec (X : Frame α) (kind : X.coord → Option Bool) :
    (pureFrame X kind).spectrum = X.spectrum ∩ {u | ¬ Mixed kind u} := rfl

theorem mixed_opposite (kind : ι → Option Bool) (x : ι → ℚ) :
    Mixed kind (-x) ↔ Mixed kind x := by
  simp only [Mixed, Pi.neg_apply, neg_ne_zero]

private theorem at_fold {f : ι → ν} {send : (ι → ℚ) → (ν → ℚ)} {fold : ν → ι}
    (hs : Relabels f send) (hf : ∀ i, fold (f i) = i)
    (x : ι → ℚ) (a : ν) (nz : send x a ≠ 0) : send x a = x (fold a) := by
  have mem : a ∈ Set.range f := by by_contra n; exact nz (hs.2 x a n)
  obtain ⟨i,rfl⟩ := mem
  rw [hs.1, hf]

private theorem mixed_via (kind : ι → Option Bool) (x : ι → ℚ) (y : ν → ℚ)
    (f : ι → ν) (fold : ν → ι) (hf : ∀ i, fold (f i) = i)
    (forward : ∀ a, y a ≠ 0 → x (fold a) ≠ 0)
    (back : ∀ i, x i ≠ 0 → y (f i) ≠ 0) :
    Mixed (kind ∘ fold) y ↔ Mixed kind x := by
  have h : ∀ b, (∃ a, (kind ∘ fold) a = some b ∧ y a ≠ 0) ↔
      ∃ i, kind i = some b ∧ x i ≠ 0 := by
    intro b
    constructor
    · rintro ⟨a,ha,ne⟩
      exact ⟨fold a,ha,forward a ne⟩
    · rintro ⟨i,hi,ne⟩
      exact ⟨f i,by rwa [Function.comp_apply,hf],back i ne⟩
  exact and_congr (h false) (h true)

theorem mixed_relabel {f : ι → ν} {send : (ι → ℚ) → (ν → ℚ)} {fold : ν → ι}
    (hs : Relabels f send) (hf : ∀ i, fold (f i) = i)
    (kind : ι → Option Bool) (x : ι → ℚ) :
    Mixed (kind ∘ fold) (send x) ↔ Mixed kind x := by
  apply mixed_via kind x (send x) f fold hf
  · intro a ne
    rwa [← at_fold hs hf x a ne]
  · intro i ni
    rwa [hs.1]

variable {l r : ι → ν} {left right : (ι → ℚ) → (ν → ℚ)}

theorem mixed_fork (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (kind : ι → Option Bool) (p : ι → ℚ) :
    Mixed (kind ∘ D.fold) (left p + right p) ↔ Mixed kind p := by
  apply mixed_via kind p _ l D.fold D.left
  · intro a ne eq
    have zl : left p a = 0 := by
      by_contra n
      exact n ((at_fold hl D.left p a n).trans eq)
    have zr : right p a = 0 := by
      by_contra n
      exact n ((at_fold hr D.right p a n).trans eq)
    exact ne (by rw [Pi.add_apply,zl,zr,zero_add])
  · intro i hi
    rw [Pi.add_apply,hl.1]
    by_cases z : right p (l i) = 0
    · rwa [z,add_zero]
    rw [at_fold hr D.right _ _ z,D.left]
    intro h
    exact hi (by linarith)

theorem pure_old (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (kind : ι → Option Bool) (S : Set (ι → ℚ)) :
    (left '' S ∪ right '' S) ∩ {u | ¬ Mixed (kind ∘ D.fold) u} =
      left '' (S ∩ {u | ¬ Mixed kind u}) ∪ right '' (S ∩ {u | ¬ Mixed kind u}) := by
  ext u
  constructor
  · rintro ⟨(⟨x,hx,rfl⟩|⟨x,hx,rfl⟩),pureU⟩
    · exact Or.inl ⟨x,⟨hx,fun h => pureU ((mixed_relabel hl D.left kind x).mpr h)⟩,rfl⟩
    · exact Or.inr ⟨x,⟨hx,fun h => pureU ((mixed_relabel hr D.right kind x).mpr h)⟩,rfl⟩
  · rintro (⟨x,⟨hx,pureX⟩,rfl⟩|⟨x,⟨hx,pureX⟩,rfl⟩)
    · exact ⟨Or.inl ⟨x,hx,rfl⟩,fun h => pureX ((mixed_relabel hl D.left kind x).mp h)⟩
    · exact ⟨Or.inr ⟨x,hx,rfl⟩,fun h => pureX ((mixed_relabel hr D.right kind x).mp h)⟩

theorem pure_fork (D : Twin l r) (hl : Relabels l left) (hr : Relabels r right)
    (kind : ι → Option Bool) (p : ι → ℚ) :
    {left p + right p, -(left p + right p)} ∩ {u | ¬ Mixed (kind ∘ D.fold) u} =
      {u | (u = left p + right p ∨ u = -(left p + right p)) ∧ ¬ Mixed kind p} := by
  ext u
  change ((u = _ ∨ u = _) ∧ ¬ Mixed (kind ∘ D.fold) u) ↔
    ((u = _ ∨ u = _) ∧ ¬ Mixed kind p)
  constructor
  · rintro ⟨e,n⟩
    refine ⟨e,?_⟩
    rcases e with rfl|rfl <;> simpa only [mixed_opposite,mixed_fork D hl hr] using n
  · rintro ⟨e,n⟩
    refine ⟨e,?_⟩
    rcases e with rfl|rfl <;> simpa only [mixed_opposite,mixed_fork D hl hr] using n

#print axioms pure_old
#print axioms pure_fork
end E949.History
