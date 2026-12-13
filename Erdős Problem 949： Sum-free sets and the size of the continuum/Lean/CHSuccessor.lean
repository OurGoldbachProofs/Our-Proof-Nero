import CHFunMono
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder

namespace E949.CHStage
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

theorem codomain_reduce {f X Y B : M} (h : IsFuncM f X Y)
    (b : ranM f ⊆ₘ B) : IsFuncM f X B := by
  constructor
  · intro p hp
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prodM.mp (h.1 _ hp)
    exact opairM_mem_prodM.mpr ⟨hx,b y (mem_ranM.mpr ⟨x,hp⟩)⟩
  · intro x hx
    obtain ⟨y,_,hy,hu⟩ := h.2 x hx
    exact ⟨y,b y (mem_ranM.mpr ⟨x,hy⟩),hy,hu⟩

theorem smaller_than_succ {μ α : M} (hμ : IsCardinalM μ) (h : α ∈ₘ succCardM μ) :
    CardLeM α μ := by
  have hs := succCardM_spec hμ
  have ha := isOrdinalM_mem hs.1.1 h
  have hc : cardM α ∈ₘ succCardM μ := by
    rcases ord_trichotomy (cardM_isCardinal α).1 ha with hlt|he|hgt
    · exact hs.1.1.1 α h _ hlt
    · rwa [he]
    · exact (mem_irreflM α (cardM_sub_ord ha _ hgt)).elim
  exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq α)))
    (cardLeM_of_subM (hs.2.2.2 _ hc (cardM_isCardinal α)))

/-- Every internal sequence of length at most μ into its successor
has bounded range. Combine all the smaller function spaces. -/
theorem successor_bound {μ D : M} (hμ : IsInfCardinalM μ) (hd : CardLeM D μ)
    (hpow : CardLeM (funsM D μ) μ) :
    CardLeM (funsM D (succCardM μ)) (succCardM μ) := by
  have hs := succCardM_spec hμ.1
  have sub := hs.1.1.1 μ hs.2.2.1
  have big : IsInfCardinalM (succCardM μ) := ⟨hs.1,subM_trans hμ.2 sub⟩
  have defn := DefFn2.fix_left defFn2_funsM D
  let family := imageM (succCardM μ) defn
  have upper : CardLeM (sUnionM family) (succCardM μ) := by
    apply cardLeM_sUnion big (image_bound defn (cardLeM_refl _))
    intro B hb
    obtain ⟨α,hα,rfl⟩ := (mem_imageM defn).mp hb
    exact cardLeM_trans (funs_mono (smaller_than_succ hμ.1 hα))
      (cardLeM_trans hpow (cardLeM_of_subM sub))
  apply cardLeM_trans _ upper
  apply cardLeM_of_subM
  intro f hf
  have fn := mem_funsM.mp hf
  have br : ranM f ⊆ₘ succCardM μ := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (range_iff fn).mp hy
    exact appM_mem fn hx
  obtain ⟨α,hα,ba⟩ := bounded hμ br (range_bound fn hd)
  exact mem_sUnionM.mpr ⟨funsM D α,(mem_imageM defn).mpr ⟨α,hα,rfl⟩,
    mem_funsM.mpr (codomain_reduce fn ba)⟩

#print axioms successor_bound
end E949.CHStage
