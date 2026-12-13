import PrepMorassRead
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing E949.Enc
open scoped FirstOrder
namespace E949.Prep.Code
variable {M : Type} [L_ZFC.Structure M] [M ⊨ ZFC]

variable (κ : M) (Q : ForcingPoset M) {G : Set M} (hG : IsGenericFilter (prodPoset (poset κ) Q) G)
local notation "ℙ" => prodPoset (poset κ) Q
local notation "ι" => embedG ℙ hG
local notation "H" => mkExt ℙ hG (Subtype.mk (Gdot ℙ) (isPName_Gdot ℙ))


theorem generic_colour :
    ∃ g : ForcingExt ℙ hG → ForcingExt ℙ hG → ForcingExt ℙ hG,
      DefFn2 _ g ∧
      (∀ i j : M, i ∈ₘ κ → j ∈ₘ κ → g (ι i) (ι j) ∈ₘ ι (succCardM (omegaM M))) ∧
      (∀ i j, g i j = g j i) ∧ (∀ i, g i i = emptyM _) ∧
      ∀ p q, opairM p q ∈ G → Valid κ p →
        ∀ i j c, edge (edgeCode p) i j c → g (ι i) (ι j) = ι c := by
  have unique : ∀ i j c d, readEdge H i j c → readEdge H i j d → c = d := by
    intro i j c d hc hd
    obtain ⟨p,hp,vp,x,y,a,_,ea,rfl,rfl,rfl⟩ := (read_iff κ Q hG _ _ _).mp hc
    obtain ⟨q,hq,vq,u,v,b,_,eb,hx,hy,rfl⟩ := (read_iff κ Q hG _ _ _).mp hd
    obtain rfl := (embedG_inj ℙ hG).mp hx
    obtain rfl := (embedG_inj ℙ hG).mp hy
    exact congrArg ι (same_edge (isGenericFilter_projLeftG hG) hp hq vp vq ea eb)
  have swap : ∀ i j c, readEdge H i j c → readEdge H j i c := by
    intro i j c h
    obtain ⟨p,hp,vp,x,y,a,ne,ea,rfl,rfl,rfl⟩ := (read_iff κ Q hG _ _ _).mp h
    exact (read_iff κ Q hG _ _ _).mpr
      ⟨p,hp,vp,y,x,a,ne.symm,(vp.colour_rule (c := a) ea).1,rfl,rfl,rfl⟩
  have hit : ∀ i j c, readEdge H i j c → value H i j = c := by
    intro i j c h
    unfold value
    split
    · exact unique _ _ _ _ (Classical.choose_spec _) h
    · next he => exact (he ⟨_,h⟩).elim
  refine ⟨value H,value_def H unique,?_,?_,?_,?_⟩
  · intro i j _ _
    unfold value
    split
    · next h =>
      have hd := Classical.choose_spec h
      obtain ⟨p,hp,vp,x,y,a,ne,ea,_,_,eq⟩ := (read_iff κ Q hG _ _ _).mp hd
      rw [eq]
      exact (embedG_mem_iff ℙ hG).mpr a.property
    · rw [← embedG_emptyM ℙ hG]
      exact (embedG_mem_iff ℙ hG).mpr (⊥ : Level M).property
  · intro i j
    by_cases h : ∃ c, readEdge H i j c
    · obtain ⟨c,hc⟩ := h
      exact (hit i j c hc).trans (hit j i c (swap i j c hc)).symm
    · have hn : ¬ ∃ c, readEdge H j i c := fun ⟨c,hc⟩ => h ⟨c,swap j i c hc⟩
      simp [value,h,hn]
  · intro i
    have hn : ¬ ∃ c, readEdge H i i c := by
      rintro ⟨c,hc⟩
      obtain ⟨_,_,_,x,y,_,ne,_,hx,hy,_⟩ := (read_iff κ Q hG _ _ _).mp hc
      exact ne ((embedG_inj ℙ hG).mp (hx.symm.trans hy))
    simp [value,hn]
  · intro p q hp vp i j c he
    obtain ⟨x,y,d,_,_,ne,e⟩ := vp.edge_mem he
    obtain ⟨e1,rfl⟩ := opairM_inj e
    obtain ⟨rfl,rfl⟩ := opairM_inj e1
    exact hit _ _ _ ((read_iff κ Q hG _ _ _).mpr ⟨p,⟨q,hp⟩,vp,i,j,d,ne,he,rfl,rfl,rfl⟩)
#print axioms generic_colour
end E949.Prep.Code
