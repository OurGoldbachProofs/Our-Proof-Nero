import HistoryPureNewFacts

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord} {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {source : X.coord → σ} {kind : σ → Option Bool} {xi : σ}

theorem pure_new_conflict
    (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    {p : X.coord → ℚ} {j : X.coord} (ne : l j ≠ r j) (marked : p j ≠ 0)
    (tag : kind xi = some false)
    {edge : Y.coord → Y.coord → Prop}
    (valid : Valid Y edge (source ∘ D.fold) (admissibleSources kind xi))
    {U : Set (Y.coord → ℚ)} {q d : Y.coord → ℚ} {k : Y.coord} {c : ℚ}
    (h : OrientedPair Y.ht Y.pair Y.spectrum U q d k c)
    {w : Y.coord → ℚ} (facts : MixedFacts Y (source ∘ D.fold) kind xi w)
    (b : Bool)
    (zero : ∀ i, D.side i = some b → w i = 0)
    (offset : ∀ i, D.side i = some b → (left p + right p) i ≠ 0 → i ∈ active U)
    (fixed : ∀ i, D.side i = some (!b) → (w i ≠ 0 ↔ (left p + right p) i ≠ 0))
    (common : ∀ i ∉ active U, w i ≠ 0 ↔ (left p + right p) i ≠ 0)
    (notMixed : ¬ Mixed (kind ∘ source ∘ D.fold) (left p + right p))
    (wm : w ∈ Y.spectrum) (tm : left p + right p ∈ Y.spectrum)
    (wk : w k ≠ 0) : False := by
  let t := left p + right p
  let src := source ∘ D.fold
  have tk : t k ≠ 0 := (common k h.marked_outside).mp wk
  have rightEntry : ∃ i, kind (src i) = some true ∧ t i ≠ 0 := by
    by_cases s : kind (src k) = some true
    · exact ⟨k,s,tk⟩
    obtain ⟨i,hi,si,high⟩ := facts.higher k wk s
    have outside : i ∉ active U := fun hi' => h.small.not_ge
      (high.le.trans (ht_le_rank Y.ht Y.pair hi'))
    exact ⟨i,si,(common i outside).mp hi⟩
  have noA : ∀ i, t i ≠ 0 → kind (src i) ≠ some false :=
    fun i hi si => notMixed ⟨⟨i,si,hi⟩,rightEntry⟩
  have inRoot : ∀ i, w i ≠ 0 → src i = xi → D.side i = none ∧ i ∈ active U := by
    intro i hi si
    have no : ¬ t i ≠ 0 := fun ti => noA i ti (by rw [si,tag])
    have used : i ∈ active U := by by_contra hn; exact no ((common i hn).mp hi)
    have notB : D.side i ≠ some b := fun e => hi (zero i e)
    have notOpp : D.side i ≠ some (!b) := fun e => no ((fixed i e).mp hi)
    refine ⟨?_,used⟩
    cases e : D.side i with
    | none => rfl
    | some u => cases u <;> cases b <;> first | contradiction | solve | simp_all
  obtain ⟨a,aw,sa⟩ := facts.marked
  have ao := (inRoot a aw sa).2
  have noB : ∀ i, D.side i = some b → t i ≠ 0 → kind (src i) ≠ some true := by
    intro i side ti
    have io := offset i side ti
    have sub : ({a,i} : Finset Y.coord) ⊆ active U := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact ao
      · exact io
    have small : low Y.ht Y.pair a i k := lt_of_le_of_lt (rank_mono Y.ht Y.pair sub) h.small
    exact (valid.1 a i k (valid.2 w wm a k aw wk)
      (valid.2 t tm i k ti tk) small).2.2.2.1 sa
  have oppB : ∀ i, D.side i = some (!b) → t i ≠ 0 → kind (src i) ≠ some true := by
    intro i side ti si
    let z := D.fold i
    have sep : l z ≠ r z := by
      intro eq
      have li : l z = i := (D.cover i).elim id (fun e => eq.trans e)
      have ri : r z = i := eq.symm.trans li
      have u := D.ls z
      have v := D.rs z
      rw [li,side] at u
      rw [ri,side] at v
      cases b <;> simp [together] at u v
    have val := twin_values D hl hr p z sep
    have nz : p z ≠ 0 := by
      rcases D.cover i with e|e
      · exact (show t (l z) = p z from val.1) ▸ (show t (l z) ≠ 0 by rwa [e])
      · exact (show t (r z) = p z from val.2) ▸ (show t (r z) ≠ 0 by rwa [e])
    cases b
    · apply noB (l z) (D.separated sep).1 (by change (left p + right p) (l z) ≠ 0; rwa [val.1])
      change kind (source (D.fold (l z))) = some true
      rwa [D.left]
    · apply noB (r z) (D.separated sep).2 (by change (left p + right p) (r z) ≠ 0; rwa [val.2])
      change kind (source (D.fold (r z))) = some true
      rwa [D.right]
  have rightRoot : ∀ i, w i ≠ 0 → kind (src i) = some true → D.side i = none := by
    intro i wi si
    have n : D.side i ≠ some b := fun s => wi (zero i s)
    have m : D.side i ≠ some (!b) := fun s => oppB i s ((fixed i s).mp wi) si
    cases e : D.side i with
    | none => rfl
    | some u => cases u <;> cases b <;> first | contradiction | solve | simp_all
  have opposite : ∃ i, D.side i = some (!b) ∧ t i ≠ 0 := new_both D hl hr ne marked (!b)
  obtain ⟨u,su,tu⟩ := opposite
  have wu := (fixed u su).mpr tu
  have rootType : kind (src u) = none := by
    have na := noA u tu
    have nb := oppB u su tu
    cases e : kind (src u) with
    | none => rfl
    | some v => cases v <;> contradiction
  obtain ⟨i,v,wi,si,wv,sv,covered⟩ := facts.cover u wu rootType
  have diff : i ≠ v := by
    intro e
    rw [← e,si,tag] at sv
    contradiction
  have root := D.avoid_private T (inRoot i wi si).1 (rightRoot v wv sv) diff covered
  rw [su] at root
  contradiction

#print axioms pure_new_conflict
end E949.History
