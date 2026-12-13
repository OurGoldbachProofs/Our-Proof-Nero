import HistoryNewGeometry

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
  {source : X.coord → σ} {kind : σ → Option Bool} {xi : σ}

/-- Only these data on mixed points are needed for the pure-centre step. -/
structure MixedFacts (X : Frame α) (source : X.coord → σ)
    (kind : σ → Option Bool) (xi : σ) (v : X.coord → ℚ) : Prop where
  higher : ∀ i, v i ≠ 0 → kind (source i) ≠ some true →
    ∃ b, v b ≠ 0 ∧ kind (source b) = some true ∧ X.ht i < X.ht b
  marked : ∃ a, v a ≠ 0 ∧ source a = xi
  cover : ∀ i, v i ≠ 0 → kind (source i) = none →
    ∃ a b, v a ≠ 0 ∧ source a = xi ∧ v b ≠ 0 ∧ kind (source b) = some true ∧
      i ∈ X.closure a b

theorem MixedFacts.lift
    (tag : kind xi = some false)
    (info : ∀ v ∈ X.spectrum, Mixed (kind ∘ source) v → MixedFacts X source kind xi v)
    {f : X.coord → Y.coord} {send : (X.coord → ℚ) → (Y.coord → ℚ)}
    (branch : Branch X Y Set.univ f) (labels : Relabels f send)
    {fold : Y.coord → X.coord} (inv : ∀ i, fold (f i) = i)
    {w : Y.coord → ℚ} (old : w ∈ send '' X.spectrum)
    (mix : Mixed (kind ∘ source ∘ fold) w) :
    MixedFacts Y (source ∘ fold) kind xi w := by
  obtain ⟨v,hv,rfl⟩ := old
  have orig : ∀ i, send v i ≠ 0 → ∃ a, f a = i ∧ v a ≠ 0 := by
    intro i hi
    have mem : i ∈ Set.range f := by by_contra n; exact hi (labels.2 v i n)
    obtain ⟨a,rfl⟩ := mem
    exact ⟨a,rfl,by rwa [labels.1] at hi⟩
  have mv : Mixed (kind ∘ source) v := by
    obtain ⟨⟨i,si,hi⟩,⟨j,sj,hj⟩⟩ := mix
    obtain ⟨a,rfl,ha⟩ := orig i hi
    obtain ⟨b,rfl,hb⟩ := orig j hj
    exact ⟨⟨a,by simpa only [Function.comp_apply,inv] using si,ha⟩,
      ⟨b,by simpa only [Function.comp_apply,inv] using sj,hb⟩⟩
  have fact := info v hv mv
  constructor
  · intro i hi si
    obtain ⟨a,rfl,ha⟩ := orig i hi
    obtain ⟨b,hb,sb,lt⟩ := fact.higher a ha (by simpa only [Function.comp_apply,inv] using si)
    exact ⟨f b,by rwa [labels.1],by simpa only [Function.comp_apply,inv] using sb,
      lt_of_not_ge (fun e => lt.not_ge ((branch.order b (Set.mem_univ _) a (Set.mem_univ _)).mpr e))⟩
  · obtain ⟨a,ha,sa⟩ := fact.marked
    exact ⟨f a,by rwa [labels.1],by simpa only [Function.comp_apply,inv] using sa⟩
  · intro i hi si
    obtain ⟨j,rfl,hj⟩ := orig i hi
    obtain ⟨a,b,ha,sa,hb,sb,cov⟩ := fact.cover j hj (by simpa only [Function.comp_apply,inv] using si)
    have ne : a ≠ b := by
      intro he
      rw [← he,sa,tag] at sb
      contradiction
    exact ⟨f a,f b,by rwa [labels.1],by simpa only [Function.comp_apply,inv] using sa,
      by rwa [labels.1],by simpa only [Function.comp_apply,inv] using sb,
      (branch.closure a (Set.mem_univ _) b (Set.mem_univ _) ne j (Set.mem_univ _)).mp cov⟩

variable {l r : X.coord → Y.coord}

theorem Twin.avoid_private (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    {i a b : Y.coord} (ha : D.side a = none) (hb : D.side b = none) (ne : a ≠ b)
    (cov : i ∈ Y.closure a b) : D.side i = none := by
  have la := D.onL a (Or.inl ha)
  have lb := D.onL b (Or.inl hb)
  have ra := D.onR a (Or.inl ha)
  have rb := D.onR b (Or.inl hb)
  have ne' : D.fold a ≠ D.fold b :=
    fun e => ne (la.symm.trans ((congrArg l e).trans lb))
  have eq : l (D.fold i) = r (D.fold i) := by
    by_contra hn
    have avoid := T.avoid (D.fold a) ⟨Set.mem_univ _,la.trans ra.symm⟩
      (D.fold b) ⟨Set.mem_univ _,lb.trans rb.symm⟩ ne' (D.fold i) ⟨Set.mem_univ _,hn⟩
    rw [la,lb] at avoid
    rcases D.cover i with e|e
    · exact avoid.1 (by rwa [e])
    · exact avoid.2 (by rwa [e])
  have li := (D.cover i).elim id (fun e => eq.trans e)
  have hl := D.ls (D.fold i)
  have hr := D.rs (D.fold i)
  rw [li] at hl
  rw [← eq,li] at hr
  unfold together at hl hr
  grind

#print axioms MixedFacts.lift
#print axioms Twin.avoid_private
end E949.History
