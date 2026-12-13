import DangerCases

namespace E949.Ranked.InitialGeometry
variable {ι α : Type} [Fintype ι] [LinearOrder α] [OrderBot α]
    {ht : ι → α} {rk : ι → ι → α} {side : ι → Option Bool}
    {A B : Set (ι → ℚ)} {x y p w z : ι → ℚ} {ξ η j : ι} {a : ℚ}

theorem initial_pair (g : InitialGeometry ht rk side A B x y ξ η)
    (hw : w ∈ initialSpectrum A B x y side) (hz : z ∈ initialSpectrum A B x y side)
    (eq : w+z = p+p) (wj : w j = p j) (zj : z j = p j) (pj : p j ≠ 0)
    (sj : side j = some true) (mixed : Mixed side p)
    (scale : ∀ i, side i = some true → p i = a*y i)
    (avoid : p ∉ initialSpectrum A B x y side) : False := by
  have signs : ∀ v ∈ initialSpectrum A B x y side, v j = p j → Mixed side v →
      ∀ i, side i = some true → v i = p i := by
    intro v hv vj mv i hi
    obtain ⟨u,hu,_,e⟩ := g.mixed_form hv mv
    have yj : y j ≠ 0 := fun h => pj (by rw [scale j sj,h,mul_zero])
    rw [scale j sj] at vj
    rw [scale i hi]
    rcases e with rfl | rfl
    · rw [g.right_value hu j sj] at vj
      have ha : a = 1 := mul_right_cancel₀ yj (vj.symm.trans (one_mul _).symm)
      rw [ha,one_mul,g.right_value hu i hi]
    · rw [Pi.neg_apply,g.right_value hu j sj] at vj
      have ha : a = -1 := mul_right_cancel₀ yj (vj.symm.trans (neg_one_mul _).symm)
      rw [ha,neg_one_mul,Pi.neg_apply,g.right_value hu i hi]
  have one : Mixed side w ∨ Mixed side z := by
    obtain ⟨i,si,pi⟩ := mixed.1
    by_cases wi : w i = 0
    · have zi : z i ≠ 0 := by
        intro h
        have e := congrFun eq i
        simp only [Pi.add_apply,wi,h] at e
        exact pi (by linarith)
      exact Or.inr ⟨⟨i,si,zi⟩,⟨j,sj,zj.symm ▸ pj⟩⟩
    · exact Or.inl ⟨⟨i,si,wi⟩,⟨j,sj,wj.symm ▸ pj⟩⟩
  have same : ∀ i, side i = some true → w i = p i ∧ z i = p i := by
    intro i hi
    have e := congrFun eq i
    simp only [Pi.add_apply] at e
    rcases one with m|m
    · have h := signs w hw wj m i hi
      exact ⟨h,by linarith⟩
    · have h := signs z hz zj m i hi
      exact ⟨by linarith,h⟩
  have sign : (∀ i, side i = some true → p i = y i) ∨
      (∀ i, side i = some true → p i = -y i) := by
    obtain ⟨v,hv,mv,he⟩ : ∃ v ∈ initialSpectrum A B x y side, Mixed side v ∧
        ∀ i, side i = some true → v i = p i := by
      rcases one with m|m
      · exact ⟨w,hw,m,signs w hw wj m⟩
      · exact ⟨z,hz,m,signs z hz zj m⟩
    obtain ⟨u,hu,_,rfl|rfl⟩ := g.mixed_form hv mv
    · exact Or.inl (fun i hi => (he i hi).symm.trans (g.right_value hu i hi))
    · exact Or.inr (fun i hi => by rw [← he i hi,Pi.neg_apply,g.right_value hu i hi])
  apply avoid
  rcases sign with h|h
  · obtain ⟨u,hu,rfl⟩ := g.positive hw (fun i hi => (same i hi).1.trans (h i hi))
    obtain ⟨v,hv,rfl⟩ := g.positive hz (fun i hi => (same i hi).2.trans (h i hi))
    refine Or.inr ⟨_,dyHull_mid hu hv,Or.inl ?_⟩
    funext i
    have e := congrFun eq i
    simp only [Pi.add_apply,mid] at e ⊢
    linarith
  · obtain ⟨u,hu,rfl⟩ := g.negative hw (fun i hi => (same i hi).1.trans (h i hi))
    obtain ⟨v,hv,rfl⟩ := g.negative hz (fun i hi => (same i hi).2.trans (h i hi))
    refine Or.inr ⟨_,dyHull_mid hu hv,Or.inr ?_⟩
    funext i
    have e := congrFun eq i
    simp only [Pi.add_apply,Pi.neg_apply,mid] at e ⊢
    linarith

#print axioms initial_pair
end E949.Ranked.InitialGeometry
