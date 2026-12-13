import MarkerDirection
namespace E949.History
open E949.Ranked E949.Restriction.Padding
noncomputable section
open scoped Classical
variable {α σ : Type} [LinearOrder α] [OrderBot α]
    {X : Frame α} {src : X.coord → σ} {side : σ → Option Bool}
    {ξ : σ} {x y : σ → ℚ} {p w z : X.coord → ℚ} {j : X.coord}


theorem unsplit_at_right
    (control : ForkControl X src side p) (hw : w ∈ X.spectrum)
    (mw : Mixed (side ∘ src) w) (sw : Shape X src side ξ x y w)
    (sz : Shape X src side ξ x y z) (eq : w+z=p+p)
    {i : X.coord} (ri : side (src i) = some true) (wi : w i ≠ 0) (same : w i = z i) :
    Unsplit X src side w := by
  intro s t split
  have ns : ∀ a, side (src a) = some true → w a ≠ 0 → p a ≠ 0 := by
    intro a ha wa pa
    have e : w a + z a = p a + p a := congrFun eq a
    exact right_sign sw sz ri wi same a ha wa (by linarith)
  rcases control.pureCentre w hw mw s t split with hs|ht
  · exact ns s split.2.2.1 split.2.2.2.1 hs
  · exact ns t (by rw [← split.2.1,split.2.2.1]) split.2.2.2.2 ht

theorem unsplit_at_left
    (control : ForkControl X src side p) (hw : w ∈ X.spectrum) (hz : z ∈ X.spectrum)
    (mw : Mixed (side ∘ src) w) (mz : Mixed (side ∘ src) z)
    (opp : ∀ t, side (src t) = some true → w t = -z t)
    {i : X.coord} (li : side (src i) = some false) (wi : w i ≠ 0) (same : w i = z i) :
    Unsplit X src side w := by
  intro s t split
  obtain ⟨ne,es,rs,ws,wt⟩ := split
  have rt : side (src t) = some true := by rw [← es,rs]
  have zs : z s ≠ 0 := fun e => ws (by rw [opp s rs,e,neg_zero])
  have zt : z t ≠ 0 := fun e => wt (by rw [opp t rt,e,neg_zero])
  rcases control.shared w hw mw z hz mz s t ⟨ne,es,rs,ws,wt⟩ ⟨ne,es,rs,zs,zt⟩ with e|h
  · exact ws (by linarith [opp s rs])
  · have v := h i (by simp [li]) wi (by rwa [← same])
    exact wi (by linarith)

theorem pure_pair_first
    (control : ForkControl X src side p)
    (shapes : ∀ v ∈ X.spectrum, Mixed (side ∘ src) v → Shape X src side ξ x y v)
    (hw : w ∈ X.spectrum) (hz : z ∈ X.spectrum)
    (pure : ¬ Mixed (side ∘ src) p) (mw : Mixed (side ∘ src) w)
    (hit : Hit X p w j) (eq : w+z=p+p) : False := by
  have sw := shapes w hw mw
  obtain ⟨i,privateI,wi,same⟩ := pair_joint sw hit eq
  have point : ∀ i, w i + z i = p i + p i := fun i => congrFun eq i
  have pi : p i ≠ 0 := fun he => wi (by linarith [point i])
  have zi : z i ≠ 0 := by rwa [← same]
  have rev : z+w=p+p := by rwa [add_comm z w]
  cases e : side (src i) with
  | none => exact privateI e
  | some b =>
    cases b with
    | false =>
      have opp : ∀ t, side (src t) = some true → w t = -z t := by
        intro t ht
        have pt : p t = 0 := by
          by_contra ne
          exact pure ⟨⟨i,e,pi⟩,⟨t,ht,ne⟩⟩
        linarith [point t]
      obtain ⟨k,hk,wk⟩ := mw.2
      have zk : z k ≠ 0 := fun he => wk (by rw [opp k hk,he,neg_zero])
      have mz : Mixed (side ∘ src) z := ⟨⟨i,e,zi⟩,⟨k,hk,zk⟩⟩
      have uw := unsplit_at_left control hw hz mw mz opp e wi same
      have uz := unsplit_at_left control hz hw mz mw
        (fun t ht => by rw [opp t ht,neg_neg]) e zi same.symm
      exact original_conflict sw (shapes z hz mz) uw uz e hk wi wk (Or.inl ⟨same,opp k hk⟩)
    | true =>
      obtain ⟨k,hk,wk⟩ := mw.1
      have pk : p k = 0 := by
        by_contra ne
        exact pure ⟨⟨k,hk,ne⟩,⟨i,e,pi⟩⟩
      have opp : w k = -z k := by linarith [point k]
      have zk : z k ≠ 0 := fun he => wk (by rw [opp,he,neg_zero])
      have mz : Mixed (side ∘ src) z := ⟨⟨k,hk,zk⟩,⟨i,e,zi⟩⟩
      have sz := shapes z hz mz
      have uw := unsplit_at_right control hw mw sw sz eq e wi same
      have uz := unsplit_at_right control hz mz sz sw rev e zi same.symm
      exact original_conflict sw sz uw uz hk e wk wi (Or.inr ⟨opp,same⟩)

theorem pure_pair
    (control : ForkControl X src side p)
    (shapes : ∀ v ∈ X.spectrum, Mixed (side ∘ src) v → Shape X src side ξ x y v)
    (hw : w ∈ X.spectrum) (hz : z ∈ X.spectrum)
    (pure : ¬ Mixed (side ∘ src) p) (m : Mixed (side ∘ src) w ∨ Mixed (side ∘ src) z)
    (hit : Hit X p w j) (eq : w+z=p+p) : False := by
  rcases m with mw|mz
  · exact pure_pair_first control shapes hw hz pure mw hit eq
  have changeSide : ∀ i, z i ≠ p i → w i ≠ p i := by
    intro i h e
    have hi : w i + z i = p i + p i := congrFun eq i
    exact h (by linarith)
  have hit' : Hit X p z j := by
    have he : w j + z j = p j + p j := congrFun eq j
    exact ⟨hit.1,by linarith [hit.2.1], fun a b ab ha hb =>
      hit.2.2 a b ab (changeSide a ha) (changeSide b hb)⟩
  exact pure_pair_first control shapes hz hw pure mz hit' (by rwa [add_comm z w])

#print axioms pure_pair
end
end E949.History

