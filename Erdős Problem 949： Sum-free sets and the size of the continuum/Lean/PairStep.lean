import PairStepCore

namespace E949.History
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α σ : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}
    {src : X.coord → σ} {side : σ → Option Bool} {ξ : σ} {x y : σ → ℚ}
    {p w z : Y.coord → ℚ} {t : X.coord → ℚ} {j : Y.coord} {u : X.coord}

/-- A single new endpoint is impossible for a mixed centre. The shape
of the old endpoint is used only when the new point is pure. -/
theorem pair_new_endpoint (D : Twin l r) {level : α}
    (T : CopyTable Set.univ l r Y.ht Y.pair Y.closure True level)
    (hl : Relabels l left) (hr : Relabels r right)
    (C : Centre Y (src ∘ D.fold) side ξ y p j)
    (cover : ∀ a, side (src (D.fold a)) = none → p a ≠ 0 →
      ∃ i k, side (src (D.fold i)) = some false ∧ side (src (D.fold k)) = some true ∧
        p i ≠ 0 ∧ p k ≠ 0 ∧ a ∈ Y.closure i k)
    (ne : l u ≠ r u) (nz : t u ≠ 0)
    (tc : Mixed (side ∘ src) t → Centre X src side ξ y t u)
    (shapeZ : Mixed (side ∘ src ∘ D.fold) z → Shape Y (src ∘ D.fold) side ξ x y z)
    (ps : ∃ b, OnSide D.side p b) (zs : ∃ c, OnSide D.side z c)
    (new : w = left t + right t ∨ w = -(left t + right t))
    (eq : w+z=p+p) (pj : p j ≠ 0) (zj : z j = p j) : False := by
  obtain ⟨b,hp⟩ := ps
  obtain ⟨c,hz⟩ := zs
  have cross : ∀ s, ∃ i, D.side i = some s ∧ w i ≠ 0 := by
    intro s
    obtain ⟨i,hi,hw⟩ := new_both D hl hr ne nz s
    refine ⟨i,hi,?_⟩
    rcases new with h|h
    · rwa [h]
    · rwa [h,Pi.neg_apply,neg_ne_zero]
  obtain ⟨bc,jroot,wb,wc⟩ := pair_separate hp hz cross eq pj zj
  obtain ⟨e,_,root,privateVal⟩ := pair_multiplier D hl hr new
  have wj : w j = p j := by
    have h : w j + z j = p j + p j := congrFun eq j
    linarith
  have tj : t (D.fold j) ≠ 0 := by
    intro ht
    exact pj (by rw [← wj,root _ jroot,ht,mul_zero])
  obtain ⟨a,ha,na,fa⟩ : ∃ a, D.side a = some b ∧ w a ≠ 0 ∧ D.fold a = u := by
    have split := D.separated ne
    have values := twin_values D hl hr t u ne
    cases b with
    | false =>
      refine ⟨_,split.1,?_,D.left _⟩
      rcases new with h|h
      · rwa [h,values.1]
      · rwa [h,Pi.neg_apply,neg_ne_zero,values.1]
    | true =>
      refine ⟨_,split.2,?_,D.right _⟩
      rcases new with h|h
      · rwa [h,values.2]
      · rwa [h,Pi.neg_apply,neg_ne_zero,values.2]
  have pa : p a ≠ 0 := by
    intro h
    exact na (by rw [wb _ ha,h,mul_zero])
  have jr : side (src (D.fold j)) = some true := C.right
  by_cases mt : Mixed (side ∘ src) t
  · obtain ⟨scale,ns,base⟩ := C.scale
    obtain ⟨amp,_,value⟩ := (tc mt).scale
    have ar : side (src (D.fold a)) = some true := by rw [fa]; exact (tc mt).right
    have bj : y (src (D.fold j)) ≠ 0 := by
      intro h
      apply pj
      exact (base j C.right pj).trans (by simp only [Function.comp_apply,h,mul_zero])
    have ba : y (src (D.fold a)) ≠ 0 := by
      intro h
      apply pa
      exact (base a ar pa).trans (by simp only [Function.comp_apply,h,mul_zero])
    apply pair_fork (amp := e*amp) bj ba ns
    · calc
        2*(e*amp)*y (src (D.fold j)) = 2*e*t (D.fold j) := by rw [value _ jr tj]; ring
        _ = w j := (root _ jroot).symm
        _ = p j := wj
        _ = _ := base j C.right pj
    · calc
        e*amp*y (src (D.fold a)) = e*t (D.fold a) := by
          rw [fa,value _ (tc mt).right nz,mul_assoc]
        _ = w a := (privateVal _ (by simp [ha])).symm
        _ = 2*p a := wb _ ha
        _ = _ := by rw [base a ar pa]; simp only [Function.comp_apply,mul_assoc]
  have pure : ∀ i, side (src (D.fold i)) = some false → w i = 0 := by
    intro i hi
    have ht : t (D.fold i) = 0 := by
      by_contra hn
      exact mt ⟨⟨D.fold i,hi,hn⟩,⟨D.fold j,jr,tj⟩⟩
    by_cases hh : D.side i = none
    · rw [root i hh,ht,mul_zero]
    · rw [privateVal i hh,ht,mul_zero]
  have sh : Shape Y (src ∘ D.fold) side ξ x y z := by
    apply shapeZ
    obtain ⟨i,_,hi,ni,_⟩ := C.axis
    have zni : z i ≠ 0 := by
      have h : w i + z i = p i + p i := congrFun eq i
      rw [pure i hi,zero_add] at h
      intro zero
      exact ni (by linarith)
    exact ⟨⟨i,hi,zni⟩,⟨j,jr,by rwa [zj]⟩⟩
  have privateRoot : ∀ i, D.side i = some b → p i ≠ 0 → side (src (D.fold i)) = none := by
    intro i hi pi
    cases hs : side (src (D.fold i)) with
    | none => rfl
    | some s =>
      exfalso
      cases s with
      | false =>
        have h := pure i hs
        rw [wb i hi] at h
        exact pi (by linarith)
      | true =>
        obtain ⟨k,hk,fold⟩ := pair_opposite D bc hi
        have same : w k = w i := by
          rw [privateVal k (by simp [hk]),privateVal i (by simp [hi]),fold]
        have ze : z k = -(2*p i) := by rw [wc k hk,wb i hi] at same; exact neg_eq_iff_eq_neg.mp same
        exact pair_mixed_old C sh pj zj hs (congrArg src fold) pi ze
  have common : ∀ i, side (src (D.fold i)) ≠ none → p i ≠ 0 → D.side i = none := by
    intro i hi pi
    rcases hp i pi with e|e|e
    · exact e
    · contradiction
    · exact (hi (privateRoot _ e pi)).elim
  obtain ⟨i,k,si,sk,ni,nk,cov⟩ := cover a (privateRoot _ ha pa) pa
  have sep : i ≠ k := by
    intro h
    rw [h,sk] at si
    contradiction
  have ar := D.avoid_private T (common i (by simp [si]) ni) (common k (by simp [sk]) nk) sep cov
  rw [ha] at ar
  contradiction

#print axioms pair_new_endpoint
end E949.History
