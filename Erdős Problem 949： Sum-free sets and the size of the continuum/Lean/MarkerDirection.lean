import MarkerAPI
namespace E949.History
open E949.Ranked E949.Restriction.Padding
noncomputable section
open scoped Classical
variable {α σ : Type} [LinearOrder α] [OrderBot α]
    {X : Frame α} {src : X.coord → σ} {side : σ → Option Bool}
    {ξ : σ} {x y : σ → ℚ} {p w z : X.coord → ℚ} {j : X.coord}


/-- A root marker violates coverage if the endpoints disagree at every
private coordinate in the first endpoint's support. -/
theorem pair_joint (sw : Shape X src side ξ x y w)
    (hit : Hit X p w j) (eq : w+z=p+p) :
    ∃ i, side (src i) ≠ none ∧ w i ≠ 0 ∧ w i = z i := by
  have e : ∀ i, w i + z i = p i + p i := fun i => congrFun eq i
  have wj : w j ≠ 0 := hit.2.1.symm ▸ hit.1
  by_contra! no
  have root : side (src j) = none := by
    by_contra he
    exact no j he wj (by linarith [e j,hit.2.1])
  obtain ⟨i,k,hi,hk,wi,wk,mem⟩ := sw.cover j root wj
  have diff : ∀ a, side (src a) ≠ none → w a ≠ 0 → w a ≠ p a := by
    intro a ha wa h
    exact no a ha wa (by linarith [e a])
  have ne : i ≠ k := by intro h; rw [h,hk] at hi; contradiction
  exact hit.2.2 i k ne (diff i (by simp [hi]) wi) (diff k (by simp [hk]) wk) mem

/- For two points sharing a nonzero right coordinate, they agree in sign
on every other shared nonzero right coordinate. -/
set_option maxHeartbeats 800000 in
theorem right_sign (sw : Shape X src side ξ x y w) (sz : Shape X src side ξ x y z)
    {i : X.coord} (ri : side (src i) = some true) (wi : w i ≠ 0) (same : w i = z i)
    (k : X.coord) (rk : side (src k) = some true) (wk : w k ≠ 0) : w k ≠ -z k := by
  intro opp
  have zi : z i ≠ 0 := by rwa [← same]
  have zk : z k ≠ 0 := by intro e; exact wk (by rw [opp,e,neg_zero])
  obtain ⟨a,na,aw,_⟩ := sw.amplitude
  obtain ⟨b,_,az,_⟩ := sz.amplitude
  have div : ∀ v : X.coord → ℚ, ∀ a : ℚ, ∀ t : X.coord, v t ≠ 0 →
      v t = 2*a*y (src t) ∨ v t = a*y (src t) →
      y (src t) ≠ 0 := by
    intro v r t h hr hz
    rcases hr with e|e <;> exact h (by rw [e,hz,mul_zero])
  have ai := (aw i ri wi).imp_right And.left
  have bi := (az i ri zi).imp_right And.left
  have ak := (aw k rk wk).imp_right And.left
  have bk := (az k rk zk).imp_right And.left
  have ni := div w a i wi ai
  have nk := div w a k wk ak
  have r : 2*a = 2*b ∨ 2*a = b ∨ a = 2*b ∨ a = b := by
    rcases ai with ai|ai <;> rcases bi with bi|bi <;>
      rw [ai,bi] at same <;> have e := mul_right_cancel₀ ni same
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  have s : 2*a = -(2*b) ∨ 2*a = -b ∨ a = -(2*b) ∨ a = -b := by
    rcases ak with ak|ak <;> rcases bk with bk|bk <;>
      rw [ak,bk,← neg_mul] at opp <;> have e := mul_right_cancel₀ nk opp
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))
  apply na
  rcases r with r|r|r|r <;> rcases s with s|s|s|s <;> linarith only [r,s]

theorem original_direction (sw : Shape X src side ξ x y w)
    (un : Unsplit X src side w) :
    ∃ a b : ℚ, 0 < a*b ∧
      (∀ i, side (src i) = some false → w i ≠ 0 → w i = a*x (src i)) ∧
      (∀ i, side (src i) = some true → w i ≠ 0 → w i = b*y (src i)) := by
  obtain ⟨b,_,right,left⟩ := sw.amplitude
  obtain ⟨a,ab,h⟩ := left un
  refine ⟨a,2*b,by linarith,h,?_⟩
  intro i hi wi
  rcases right i hi wi with h|⟨_,k,split,_⟩
  · exact h
  · exact (un i k split).elim

theorem original_conflict (sw : Shape X src side ξ x y w)
    (sz : Shape X src side ξ x y z) (uw : Unsplit X src side w)
    (uz : Unsplit X src side z) {i k : X.coord}
    (li : side (src i) = some false) (rk : side (src k) = some true)
    (wi : w i ≠ 0) (wk : w k ≠ 0)
    (opposite : (w i = z i ∧ w k = -z k) ∨ (w i = -z i ∧ w k = z k)) : False := by
  obtain ⟨a,b,pos,aw,bw⟩ := original_direction sw uw
  obtain ⟨c,d,pos',az,bz⟩ := original_direction sz uz
  have ai := aw i li wi
  have bk := bw k rk wk
  have nx : x (src i) ≠ 0 := fun e => wi (by rw [ai,e,mul_zero])
  have ny : y (src k) ≠ 0 := fun e => wk (by rw [bk,e,mul_zero])
  have zi : z i ≠ 0 := by
    intro e
    apply wi
    rcases opposite with h|h <;> simp only [h.1,e,neg_zero]
  have zk : z k ≠ 0 := by
    intro e
    apply wk
    rcases opposite with h|h <;> simp only [h.2,e,neg_zero]
  have ci := az i li zi
  have dk := bz k rk zk
  rcases opposite with ⟨f,g⟩|⟨f,g⟩
  · rw [ai,ci] at f
    rw [bk,dk,← neg_mul] at g
    rw [mul_right_cancel₀ nx f,mul_right_cancel₀ ny g,mul_neg] at pos
    linarith
  · rw [ai,ci,← neg_mul] at f
    rw [bk,dk] at g
    rw [mul_right_cancel₀ nx f,mul_right_cancel₀ ny g,neg_mul] at pos
    linarith

#print axioms pair_joint
#print axioms right_sign
#print axioms original_conflict
end
end E949.History


