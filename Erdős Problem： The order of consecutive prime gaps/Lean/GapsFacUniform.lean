import Mathlib

namespace Gaps.Fac
open scoped Classical
variable {I : Type*} [LinearOrder I] {k : ℕ} (s : Finset I) (hs : s.card = k)

private theorem imageCard (σ : Equiv.Perm I) (h : s.card = k) :
    (s.image σ).card = k := (Finset.card_image_of_injective s σ.injective).trans h

private def imagePerm (σ : Equiv.Perm I) : ↥s ≃ ↥(s.image σ) where
  toFun i := ⟨σ i,Finset.mem_image.mpr ⟨i,i.property,rfl⟩⟩
  invFun j := ⟨σ.symm j,by
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp j.property
    rw [← h,σ.symm_apply_apply]
    exact hx⟩
  left_inv i := Subtype.ext (σ.symm_apply_apply _)
  right_inv j := Subtype.ext (σ.apply_symm_apply _)

noncomputable def sortedPerm (σ : Equiv.Perm I) : Fin k ≃ ↥s :=
  ((s.image σ).orderIsoOfFin (imageCard s σ hs)).toEquiv.trans (imagePerm s σ).symm

include hs in
theorem sortedPerm_mono (σ : Equiv.Perm I) :
    StrictMono (fun i => σ (sortedPerm s hs σ i).val) := by
  intro i j hij
  change σ (σ.symm _) < σ (σ.symm _)
  rw [σ.apply_symm_apply, σ.apply_symm_apply]
  exact ((s.image σ).orderIsoOfFin (imageCard s σ hs)).strictMono hij

theorem sortedPerm_unique (σ : Equiv.Perm I) (e : Fin k ≃ ↥s)
    (h : StrictMono (fun i => σ (e i).val)) : sortedPerm s hs σ = e := by
  have eq (f : Fin k ≃ ↥s) (hf : StrictMono (fun i => σ (f i).val)) :=
    Finset.orderEmbOfFin_unique (imageCard s σ hs)
      (fun i => Finset.mem_image.mpr ⟨_,(f i).property,rfl⟩) hf
  ext i
  exact σ.injective (congrFun ((eq _ (sortedPerm_mono s hs σ)).trans (eq e h).symm) i)

theorem sortedPerm_congr (σ τ : Equiv.Perm I)
    (h : ∀ i j : ↥s, σ i.val < σ j.val ↔ τ i.val < τ j.val) :
    sortedPerm s hs σ = sortedPerm s hs τ :=
  sortedPerm_unique s hs σ _ fun i j hij => (h _ _).mpr (sortedPerm_mono s hs τ hij)

private theorem twist (σ : Equiv.Perm I) (r : Equiv.Perm ↥s) :
    sortedPerm s hs ((Equiv.Perm.ofSubtype r).trans σ) =
      (sortedPerm s hs σ).trans r.symm := by
  apply sortedPerm_unique
  intro i j hij
  simp only [Equiv.trans_apply, Equiv.Perm.ofSubtype_apply_coe, Equiv.apply_symm_apply]
  exact sortedPerm_mono s hs σ hij

theorem sortedPerm_card [Fintype I] (e : Fin k ≃ ↥s) :
    (Finset.univ.filter (fun σ : Equiv.Perm I => sortedPerm s hs σ = e)).card * k.factorial ≤
      (Fintype.card I).factorial := by
  let A := Finset.univ.filter (fun σ : Equiv.Perm I => sortedPerm s hs σ = e)
  let f : ↥A × Equiv.Perm ↥s → Equiv.Perm I :=
    fun p => (Equiv.Perm.ofSubtype p.2).trans p.1.val
  have inj : Function.Injective f := by
    rintro ⟨a,r⟩ ⟨b,t⟩ h
    change (Equiv.Perm.ofSubtype r).trans a.val = (Equiv.Perm.ofSubtype t).trans b.val at h
    have eq := congrArg (sortedPerm s hs) h
    rw [twist,twist,(Finset.mem_filter.mp a.property).2,(Finset.mem_filter.mp b.property).2] at eq
    have rt : r.symm = t.symm := by
      apply Equiv.ext
      intro x
      obtain ⟨i,rfl⟩ := e.surjective x
      exact DFunLike.congr_fun eq i
    have : r = t := by simpa using congrArg Equiv.symm rt
    subst t
    have ab : a.val = b.val := by
      apply Equiv.ext
      intro x
      obtain ⟨y,rfl⟩ := (Equiv.Perm.ofSubtype r).surjective x
      exact DFunLike.congr_fun h y
    rw [Subtype.ext ab]
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_perm,Fintype.card_perm,Fintype.card_coe,
    Fintype.card_coe,hs] at c
  exact c

#print axioms sortedPerm_card
end Gaps.Fac
