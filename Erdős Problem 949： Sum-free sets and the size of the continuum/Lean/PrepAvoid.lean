import PrepSelect
import CHStage
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Prep
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {k I J : M} {A B u v : M → M}

theorem avoid_one {X : M} (d : DefFn1 M B) (b : Blocks J B) (lt : ¬ CardLeM J X) :
    ∃ j, j ∈ₘ J ∧ ∀ x, x ∈ₘ B j → ¬ x ∈ₘ X := by
  by_contra! bad
  obtain ⟨f,df,hf⟩ := CH.select_internal J X (CH.family_mem_def d)
    (fun j hj => by obtain ⟨x,hx,h⟩ := bad j hj; exact ⟨x,h,hx⟩)
  have inside := fun j hj => (hf j hj).1
  refine lt ⟨mkFuncM J df,isFuncM_mkFuncM df inside,?_⟩
  intro i hi j hj eq
  rw [appM_mkFuncM df inside hi,appM_mkFuncM df inside hj] at eq
  by_contra ne
  exact b.2 i j hi hj ne _ (hf i hi).2 (by rw [eq]; exact (hf j hj).2)

theorem avoid (hk : IsInfCardinalM k) (ki : CardLeM k I) (kj : CardLtM k J)
    (da : DefFn1 M A) (db : DefFn1 M B) (du : DefFn1 M u)
    (a : Blocks I A) (b : Blocks J B) (small : ∀ i, i ∈ₘ I → CardLeM (u i) k)
    (tiny : ∀ j, j ∈ₘ J → CardLtM (v j) k) :
    ∃ i j, i ∈ₘ I ∧ j ∈ₘ J ∧ (∀ x, x ∈ₘ A i → ¬ x ∈ₘ v j) ∧
      ∀ y, y ∈ₘ B j → ¬ y ∈ₘ u i ∧ ¬ y ∈ₘ A i := by
  obtain ⟨f,hf,inj⟩ := ki
  have df := DefFn2.fix_left defFn2_appM f
  let K := imageM k df
  have sub : K ⊆ₘ I := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := (mem_imageM df).mp hi
    exact appM_mem hf hx
  have lower : CardLeM k K := by
    have inside : ∀ x, x ∈ₘ k → (f ⬝ₘ x) ∈ₘ K := fun x hx => (mem_imageM df).mpr ⟨x,hx,rfl⟩
    refine ⟨mkFuncM k df,isFuncM_mkFuncM df inside,?_⟩
    intro x hx y hy eq
    rw [appM_mkFuncM df inside hx,appM_mkFuncM df inside hy] at eq
    exact inj _ hx _ hy eq
  have upper := CHStage.image_bound df (cardLeM_of_subM (subM_refl k))
  have occ : CardLeM (sUnionM (imageM K du)) k := by
    apply cardLeM_sUnion hk (CHStage.image_bound du upper)
    intro Y hy
    obtain ⟨i,hi,rfl⟩ := (mem_imageM du).mp hy
    exact small _ (sub i hi)
  have blocks : CardLeM (sUnionM (imageM K da)) k := by
    apply cardLeM_sUnion hk (CHStage.image_bound da upper)
    intro Y hy
    obtain ⟨i,hi,rfl⟩ := (mem_imageM da).mp hy
    obtain ⟨n,hn,eq⟩ := a.1 _ (sub i hi)
    exact cardLeM_trans (cardLeM_of_cardEqM eq)
      (cardLeM_of_subM (subM_trans (omegaM_isOrdinal.1 _ hn) hk.2))
  obtain ⟨j,hj,dis⟩ := avoid_one db b (fun le => kj.2 (cardLeM_antisymm kj.1
    (cardLeM_trans le (cardLeM_union hk occ blocks))))
  have ak : Blocks K A := ⟨fun i hi => a.1 i (sub i hi),
    fun i l hi hl => a.2 i l (sub i hi) (sub l hl)⟩
  obtain ⟨i,hi,good⟩ := avoid_one (X := v j) da ak
    (fun le => (tiny j hj).2 (cardLeM_antisymm (tiny j hj).1 (cardLeM_trans lower le)))
  refine ⟨i,j,sub i hi,hj,good,?_⟩
  intro y hy
  exact ⟨fun h => dis y hy (mem_unionM.mpr (.inl (mem_sUnionM.mpr
    ⟨_,(mem_imageM du).mpr ⟨i,hi,rfl⟩,h⟩))),
    fun h => dis y hy (mem_unionM.mpr (.inr (mem_sUnionM.mpr
    ⟨_,(mem_imageM da).mpr ⟨i,hi,rfl⟩,h⟩)))⟩

#print axioms avoid
end E949.Prep
