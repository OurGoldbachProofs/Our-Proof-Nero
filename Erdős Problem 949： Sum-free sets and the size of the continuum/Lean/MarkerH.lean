import MarkerAPI
import HBase

namespace E949.History
open E949.Ranked E949.Restriction.Padding
open scoped Classical
variable {α σ : Type} [LinearOrder α] [OrderBot α]
    {X : Frame α} {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ}
    {x y : σ → ℚ} {p w : X.coord → ℚ} {j : X.coord}

theorem marker_H (hit : Hit X p w j)
    (mc : Mixed (side ∘ src) p → Centre X src side ξ y p j)
    (mw : Mixed (side ∘ src) w → Shape X src side ξ x y w)
    (mixed : Mixed (side ∘ src) p ∨ Mixed (side ∘ src) w) :
    ¬ highMarker X.ht X.pair p w := by
  intro high
  have wj : w j ≠ 0 := hit.2.1.symm ▸ hit.1
  by_cases mp : Mixed (side ∘ src) p
  · have centre := mc mp
    by_cases mixedW : Mixed (side ∘ src) w
    · have shape := mw mixedW
      obtain ⟨k,sk,wk,top⟩ := shape.top
      have pk : p k ≠ 0 := by
        intro he
        exact pure_left_high X.ht X.pair k he wk top high
      obtain ⟨scale,_,hs⟩ := centre.scale
      obtain ⟨amp,_,ha,_⟩ := shape.amplitude
      refine mixed_high X.ht X.pair hit.2.1 hit.1 k top wk (y ∘ src) scale amp
        (hs j centre.right hit.1) (hs k sk pk) ?_ ?_ high
      · rcases ha j centre.right wj with e|⟨_,t,split,bound⟩
        · exact Or.inl e
        have pt : p t = 0 := by
          by_contra hn
          exact centre.unique j t ⟨split.1,split.2.1,centre.right,hit.1,hn⟩
        exact Or.inr ⟨t,split.2.2.2.2,pt,bound⟩
      · rcases ha k sk wk with e|⟨e,_⟩
        · exact Or.inr e
        · exact Or.inl e
    · obtain ⟨i,_,si,pi,bound⟩ := centre.axis
      have wi : w i = 0 := by
        by_contra hn
        exact mixedW ⟨⟨i,si,hn⟩,⟨j,centre.right,wj⟩⟩
      exact mixed_pure_high X.ht X.pair hit.2.1 hit.1 i pi wi bound high
  · have shape := mw (mixed.resolve_left mp)
    obtain ⟨k,sk,wk,top⟩ := shape.top
    have pk : p k ≠ 0 := fun he => pure_left_high X.ht X.pair k he wk top high
    have left : ∀ i, side (src i) = some false → p i = 0 := by
      intro i si
      by_contra ne
      exact mp ⟨⟨i,si,ne⟩,⟨k,sk,pk⟩⟩
    obtain ⟨i,_,si,wi,bound⟩ := shape.axis
    have right : ∀ r, side (src r) = some true → w r ≠ 0 → w r = 2*p r := by
      intro r sr wr
      exact marker_pair X.ht X.pair high i r (bound r sr wr) (by simpa [left i si] using wi)
    have root : side (src j) = none := by
      cases e : side (src j) with
      | none => rfl
      | some b =>
        cases b
        · exact (hit.1 (left j e)).elim
        · have he := right j e wj
          have eq := hit.2.1
          exact (hit.1 (by linarith)).elim
    obtain ⟨a,b,sa,sb,wa,wb,cover⟩ := shape.cover j root wj
    have ne : a ≠ b := by
      intro e
      rw [e,sb] at sa
      contradiction
    have wb' : w b ≠ p b := by
      intro eq
      have he := right b sb wb
      exact wb (by linarith)
    exact hit.2.2 a b ne (by rwa [left a sa]) wb' cover

#print axioms marker_H
end E949.History
