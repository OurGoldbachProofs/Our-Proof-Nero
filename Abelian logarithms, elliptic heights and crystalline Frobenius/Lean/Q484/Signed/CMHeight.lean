import Mathlib

namespace Q484.Signed

open Cardinal MvPolynomial

private theorem cmLift {K A B ι : Type*} [Field K] [CommRing A] [IsDomain A]
    [CommRing B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (x : ι → A)
    (h : AlgebraicIndependent K (f ∘ x)) (a : A) (ha : a ≠ 0) (hz : f a = 0) :
    AlgebraicIndependent K (fun o : Option ι => o.elim a x) := by
  apply ((h.of_comp f).option_iff_transcendental a).mpr
  intro halg
  obtain ⟨r, hr, s, hs⟩ := halg.exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero ha)
  have he : f (r : A) = 0 := by
    change f (algebraMap _ A r) = 0
    rw [hs, map_mul, hz, zero_mul]
  have hm : (r : A) ∈ (aeval x : MvPolynomial ι K →ₐ[K] A).range := by
    rw [MvPolynomial.aeval_range]
    exact r.property
  obtain ⟨p, hp⟩ := hm
  change aeval x p = (r : A) at hp
  have hp0 : p = 0 := by
    apply (algebraicIndependent_iff_injective_aeval.mp h)
    have hc : f.comp (aeval x) = aeval (f ∘ x) := by ext; simp
    rw [map_zero, ← hc, AlgHom.comp_apply, hp, he]
  apply hr
  apply Subtype.ext
  rw [← hp, hp0, map_zero]
  rfl

theorem cmHeightOfIndependent {K L ι τ : Type*} [Field K] [Field L] [Algebra K L]
    [Finite ι] [Finite τ] (f : MvPolynomial ι K →ₐ[K] L) (x : τ → MvPolynomial ι K)
    (h : AlgebraicIndependent K (f ∘ x)) (hn : Nat.card ι ≤ Nat.card τ + 1) :
    (RingHom.ker f).height ≤ 1 := by
  classical
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  apply (Ideal.height_le_iff (n := 1)).mpr
  intro q hq hlt
  by_cases hbot : q = ⊥
  · subst q
    simp
  obtain ⟨a, ha, hqa⟩ := Set.not_subset.mp
    (show ¬ (RingHom.ker f : Set (MvPolynomial ι K)) ⊆ q from hlt.not_ge)
  obtain ⟨b, hb, hb0⟩ := Set.not_subset.mp
    (show ¬ (q : Set (MvPolynomial ι K)) ⊆ (⊥ : Ideal (MvPolynomial ι K)) from
      (bot_lt_iff_ne_bot.mpr hbot).not_ge)
  let π := Ideal.Quotient.mkₐ K q
  let g := Ideal.Quotient.liftₐ q f (fun _ hm => hlt.le hm)
  have h1 := cmLift g (π ∘ x) h (π a)
    (fun e => hqa (Ideal.Quotient.eq_zero_iff_mem.mp e)) ha
  have hh : AlgebraicIndependent K (π ∘ (fun o : Option τ => o.elim a x)) := by
    convert h1 using 1
    funext o
    cases o <;> rfl
  have h2 := cmLift π _ hh b hb0 (Ideal.Quotient.eq_zero_iff_mem.mpr hb)
  have hcard := h2.lift_cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain] at hcard
  have ht := Cardinal.toNat_le_toNat hcard (by simp)
  let _ := Fintype.ofFinite τ
  simp only [Cardinal.toNat_lift, Cardinal.toNat_mk, Nat.card_eq_fintype_card,
    Fintype.card_option] at ht hn
  omega

theorem cmHeight {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Finite ι]
    (y : ι → L)
    (hn : Nat.card ι ≤ (Algebra.trdeg K (IntermediateField.adjoin K (Set.range y))).toNat + 1) :
    (RingHom.ker (MvPolynomial.aeval y : MvPolynomial ι K →ₐ[K] L)).height ≤ 1 := by
  classical
  let E := IntermediateField.adjoin K (Set.range y)
  let v : ι → E := fun i => ⟨y i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin K (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin K (Set.range v)).map E.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin K (Set.range v))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := K) (Set.range v)
  have : Finite t := ((Set.finite_range v).subset ht).to_subtype
  choose j hj using fun i : t => ht i.property
  apply cmHeightOfIndependent _ (fun i : t => X (j i))
  · have hi := hb.1.map' (f := E.val) E.val.injective
    convert hi using 1
    funext i
    rw [Function.comp_apply, aeval_X, Function.comp_apply, ← hj i]
    rfl
  · rw [← hb.cardinalMk_eq_trdeg] at hn
    exact hn

end Q484.Signed
