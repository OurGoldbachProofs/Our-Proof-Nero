import CHClosure
import Erdos1127.Constructible.CH

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Constructible
open scoped FirstOrder

namespace E949.CHStage

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Decode each function by the fibre over a designated value. -/
theorem powerset_bound (X : M) {Y a b : M} (ha : a ∈ₘ Y) (hb : b ∈ₘ Y) (ne : a ≠ b) :
    CardLeM (powersetM X) (funsM X Y) := by
  classical
  have pred : Def2 M (fun f n => (f ⬝ₘ n) = a) := Def2.of_def3_third a defFn2_appM
  let decode := fun f => sepM X (Def1.of_def2_left f pred)
  have hd : DefFn1 M decode := CHClosure.section_def pred X
  have cod : ∀ f : M, f ∈ₘ funsM X Y → decode f ∈ₘ powersetM X :=
    fun f _ => mem_powersetM.mpr (sepM_sub _)
  refine cardLeM_of_surj (isFuncM_mkFuncM hd cod) ?_
  intro A hA
  let bit := fun n => if n ∈ₘ A then a else b
  have hbit : DefFn1 M bit := by
    have h : Def2 M (fun n _ => n ∈ₘ A) := Def2.of_def1_left (Def1.mem_const A)
    apply ((h.and (Def2.of_def1_right (Def1.eq_const a))).or
      (h.not.and (Def2.of_def1_right (Def1.eq_const b)))).iff_of_equiv
    intro n z
    by_cases hn : n ∈ₘ A <;> simp [bit,hn,eq_comm]
  have vals : ∀ n : M, n ∈ₘ X → bit n ∈ₘ Y := by
    intro n _
    by_cases hn : n ∈ₘ A
    · simpa [bit,hn] using ha
    · simpa [bit,hn] using hb
  have hf := mem_funsM.mpr (isFuncM_mkFuncM hbit vals)
  refine ⟨_,hf,(appM_mkFuncM hd cod hf).trans ?_⟩
  apply extM
  intro n
  unfold decode
  rw [mem_sepM]
  constructor
  · rintro ⟨hn,e⟩
    rw [appM_mkFuncM hbit vals hn] at e
    by_contra no
    exact ne (by simpa [bit,no] using e.symm)
  · intro hn
    have hx := mem_powersetM.mp hA n hn
    refine ⟨hx,?_⟩
    rw [appM_mkFuncM hbit vals hx]
    exact if_pos hn

theorem continuum_upper {κ : M} (hκ : IsInfCardinalM κ)
    (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardLeM (powersetM (omegaM M)) κ := by
  have ha := hκ.2 (emptyM M) mem_omegaM_zero
  have hb := hκ.2 _ (mem_omegaM_succ mem_omegaM_zero)
  have ne : emptyM M ≠ succOrdM (emptyM M) := by
    intro h
    have he : emptyM M ∈ₘ succOrdM (emptyM M) := mem_succOrdM.mpr (.inl rfl)
    rw [← h] at he
    exact notMem_emptyM _ he
  exact cardLeM_trans (powerset_bound _ ha hb ne) power

theorem continuum_infinite : IsInfCardinalM (cardM (powersetM (omegaM M))) := by
  have h : cardM (omegaM M) ∈ₘ cardM (powersetM (omegaM M)) :=
    cardM_lt_iff.mpr (cantor_cardLtM (omegaM M))
  rw [cardM_eq_self omegaM_isCardinal] at h
  exact ⟨cardM_isCardinal _,(cardM_isCardinal _).1.1 _ h⟩

theorem limit_below_continuum {κ : M} (hκ : IsCardinalM κ)
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (bound : CardLeM κ (succCardM (cardM (powersetM (omegaM M))))) :
    CardLeM κ (powersetM (omegaM M)) := by
  have hs := succCardM_spec (cardM_isCardinal (powersetM (omegaM M)))
  have sub := (cardLeM_iff_subM hκ hs.1).mp bound
  have lt := ord_mem_of_ssub hκ.1 hs.1.1 sub (limit _ continuum_infinite)
  exact cardLeM_trans (cardLeM_of_subM (hs.2.2.2 κ lt hκ))
    (cardLeM_of_cardEqM (cardM_cardEq _))

theorem continuum_eq {κ : M} (hκ : IsInfCardinalM κ)
    (limit : ∀ μ : M, IsInfCardinalM μ → κ ≠ succCardM μ)
    (power : CardLeM (funsM (omegaM M) κ) κ)
    (bound : CardLeM κ (succCardM (cardM (powersetM (omegaM M))))) :
    CardEqM κ (powersetM (omegaM M)) :=
  cardLeM_antisymm (limit_below_continuum hκ.1 limit bound) (continuum_upper hκ power)

#print axioms continuum_eq
end E949.CHStage
