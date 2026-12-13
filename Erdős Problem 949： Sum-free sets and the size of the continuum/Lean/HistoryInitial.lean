import HistoryInvariant

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α]

def admissibleSources {σ : Type} (side : σ → Option Bool) (xi a b k : σ) : Prop :=
  (side k = none → together (side a) (side b)) ∧
  (a = xi → side b ≠ some true) ∧ (b = xi → side a ≠ some true)

variable {X Y : Frame α} {l r : X.coord → Y.coord}

theorem allowed_initial
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (xi : Y.coord)
    (high : ∀ b, D.side b = some true → ∀ k, Y.ht k ≤ rank Y.ht Y.pair {xi,b}) :
    ∀ a b k, low Y.ht Y.pair a b k → admissibleSources D.side xi a b k := by
  intro a b k h
  refine ⟨fun hk => ranked_cross D T a b k h (Or.inr hk),?_,?_⟩
  · rintro rfl hb
    exact (not_lt_of_ge (high b hb k)) h
  · intro e ha
    subst b
    unfold low at h
    rw [Finset.pair_comm] at h
    exact (not_lt_of_ge (high a ha k)) h

theorem valid_mixed_initial
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (xi : Y.coord)
    (high : ∀ b, D.side b = some true → ∀ k, Y.ht k ≤ rank Y.ht Y.pair {xi,b}) :
    Valid Y (fun _ _ => True) id (admissibleSources D.side xi) :=
  valid_initial _ _ (allowed_initial D T xi high)

theorem valid_pure_initial
    (D : Twin l r)
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure False ⊥)
    (xi : Y.coord)
    (high : ∀ b, D.side b = some true → ∀ k, Y.ht k ≤ rank Y.ht Y.pair {xi,b})
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    (hl : Relabels l left) (hr : Relabels r right)
    (pureSpec : Y.spectrum = left '' X.spectrum ∪ right '' X.spectrum) :
    Valid Y (fun a b => together (D.side a) (D.side b)) id (admissibleSources D.side xi) := by
  constructor
  · intro a b k ha hb h
    have ok := allowed_initial D T xi high a b k h
    refine ⟨?_,fun e => e,ok⟩
    by_contra sep
    exact sep (ok.1 (shared_branch _ _ _ ha hb sep))
  · intro t ht a b hta htb
    rw [pureSpec] at ht
    rcases ht with ⟨x,_,rfl⟩|⟨x,_,rfl⟩
    · have ra : a ∈ Set.range l := by by_contra n; exact hta (hl.2 x a n)
      have rb : b ∈ Set.range l := by by_contra n; exact htb (hl.2 x b n)
      obtain ⟨i,rfl⟩ := ra
      obtain ⟨j,rfl⟩ := rb
      by_contra sep
      cases (shared_branch _ _ _ (D.ls i) (D.ls j) sep)
    · have ra : a ∈ Set.range r := by by_contra n; exact hta (hr.2 x a n)
      have rb : b ∈ Set.range r := by by_contra n; exact htb (hr.2 x b n)
      obtain ⟨i,rfl⟩ := ra
      obtain ⟨j,rfl⟩ := rb
      by_contra sep
      cases (shared_branch _ _ _ (D.rs i) (D.rs j) sep)

theorem valid_source_purity {σ : Type} (kind : σ → Option Bool) (xi : σ)
    {edge : X.coord → X.coord → Prop} {source : X.coord → σ}
    (v : Valid X edge source (admissibleSources kind xi)) (g : Good (full X))
    {p j U} (d : Danger X p j U)
    (pureT : ∀ t ∈ X.spectrum, (t ∈ (fun u => p+u) '' U ∨
      ∃ x y a b, Mix p U x a ∧ Mix p U y b ∧ t = x-y) →
      clique (fun i k => together (kind (source i)) (kind (source k))) t) :
    clique (fun i k => together (kind (source i)) (kind (source k))) p := by
  obtain ⟨hj,small,hu,_,hp,neg,_,x,y,a,b,hx,hy,hd⟩ := d
  apply (witness_graph X.ht X.pair g.2.2 g.1 g.2.1 hj small hu hp neg hx hy hd v.1 v.2).2.1
    kind (fun _ _ _ h => h.1)
  rintro t (rfl|⟨u,h,rfl⟩)
  · exact pureT _ hd (Or.inr ⟨x,y,a,b,hx,hy,rfl⟩)
  · exact pureT _ (hp _ h) (Or.inl ⟨u,h,rfl⟩)

#print axioms valid_mixed_initial
#print axioms valid_pure_initial
#print axioms valid_source_purity
end
end E949.History

