import Q484.Curve.DistinctThree
import Q484.Curve.FrobeniusThree
import Q484.Curve.RootsThree

namespace Q484.Curve
open Polynomial
open scoped Classical

noncomputable abbrev QuinticRootSet := (descentQuintic ℚ).rootSet (descentQuintic ℚ).SplittingField

theorem quinticRootCard : Fintype.card QuinticRootSet = 5 :=
  (Polynomial.card_rootSet_eq_natDegree descentQuinticRat.separable
    (Polynomial.SplittingField.splits _)).trans (descentQuinticDegree ℚ)

noncomputable def quinticAction : (descentQuintic ℚ).Gal →* Equiv.Perm QuinticRootSet :=
  @MulAction.toPermHom _ _ _ (Polynomial.Gal.galActionAux (descentQuintic ℚ))

theorem quinticActionApply (σ : (descentQuintic ℚ).Gal) (x : QuinticRootSet) :
    (quinticAction σ x).val = σ x.val := rfl

theorem quinticActionInjective : Function.Injective quinticAction := by
  intro σ τ h
  apply Polynomial.Gal.ext
  intro x hx
  exact congrArg (fun f : Equiv.Perm QuinticRootSet => (f ⟨x,hx⟩).val) h

theorem quinticActionFullOfSwap (σ : (descentQuintic ℚ).Gal)
    (hs : (quinticAction σ).IsSwap) : Function.Bijective quinticAction := by
  classical
  refine ⟨quinticActionInjective, fun x =>
    (congrArg (x ∈ ·) (show quinticAction.range = ⊤ from ?_)).mpr (Subgroup.mem_top x)⟩
  apply Equiv.Perm.subgroup_eq_top_of_swap_mem
  · rw [quinticRootCard]; decide
  · rw [quinticRootCard, Fintype.card_eq_nat_card,
      Nat.card_congr (MonoidHom.ofInjective quinticActionInjective).toEquiv.symm]
    have hp : (descentQuintic ℚ).natDegree.Prime := by rw [descentQuinticDegree]; decide
    simpa only [descentQuinticDegree] using Polynomial.Gal.prime_degree_dvd_card descentQuinticRat hp
  · exact ⟨σ, rfl⟩
  · exact hs

theorem quinticFrobSwap {K : Type*} [Field K] [DecidableEq K]
    (σ : (descentQuintic ℚ).Gal) (r : QuinticRootSet → K) (hi : Function.Injective r)
    (hf : ∀ x, r (quinticAction σ x) = r x ^ 3)
    (hc : (Finset.univ.filter (fun x => r x ^ 27 = r x)).card = 3) :
    (quinticAction (σ ^ 3)).IsSwap := by
  classical
  have hp (x : QuinticRootSet) : r (quinticAction (σ ^ 3) x) = r x ^ 27 := by
    rw [map_pow, pow_succ, sq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf, hf, hf,
      ← pow_mul, ← pow_mul]
  rw [← Equiv.Perm.card_support_eq_two]
  have he : (quinticAction (σ ^ 3)).support =
      (Finset.univ.filter (fun x => r x ^ 27 = r x))ᶜ := by
    ext x
    rw [Equiv.Perm.mem_support, Finset.mem_compl, Finset.mem_filter,
      and_iff_right (Finset.mem_univ x), ← hp, hi.eq_iff]
  rw [he, Finset.card_compl, quinticRootCard, hc]

theorem quinticDoubleTransitiveOfFull (h : Function.Bijective quinticAction)
    (a b c d : QuinticRootSet) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : (descentQuintic ℚ).Gal, σ a.val = c.val ∧ σ b.val = d.val := by
  classical
  have hn : c ≠ Equiv.swap a c b := by
    have hne := (Equiv.swap a c).injective.ne hab
    rw [Equiv.swap_apply_left] at hne
    exact hne
  obtain ⟨σ,hσ⟩ := h.2 (Equiv.swap (Equiv.swap a c b) d * Equiv.swap a c)
  refine ⟨σ, ?_, ?_⟩
  · rw [← quinticActionApply, hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hn hcd]
  · rw [← quinticActionApply, hσ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

open NumberField

set_option maxHeartbeats 1000000 in
theorem quinticGaloisFull : Function.Bijective quinticAction := by
  obtain ⟨Q,hQ,σ,hc,hσ⟩ := quinticFrobThree
  letI := Ideal.Quotient.field Q
  let r := fun x : QuinticRootSet => Ideal.Quotient.mk Q (integralQuinticRoot x)
  have hi : Function.Injective r := quinticDistinctThree Q
  have hr (x : QuinticRootSet) : r x ^ 5 = r x ^ 3 + 1 := by
    simpa only [r,map_pow,map_add,map_one] using
      congrArg (Ideal.Quotient.mk Q) (integralQuinticRelation x)
  have hf (x : QuinticRootSet) : r (quinticAction σ x) = r x ^ 3 := by
    have he : integralQuinticRoot (quinticAction σ x) = σ • integralQuinticRoot x := by
      apply Subtype.ext
      rfl
    unfold r
    rw [he]
    exact hσ _
  exact quinticActionFullOfSwap _ (quinticFrobSwap σ r hi hf (rootsThree quinticRootCard r hi hr).2)

theorem quinticDoubleTransitive (a b c d : QuinticRootSet) (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : (descentQuintic ℚ).Gal, σ a.val = c.val ∧ σ b.val = d.val :=
  quinticDoubleTransitiveOfFull quinticGaloisFull a b c d hab hcd

#print axioms quinticDoubleTransitive

end Q484.Curve


