import Q484.Curve.LocalOrbit
import Q484.Curve.LocalCompletion

namespace Q484.Curve
noncomputable section
open Polynomial
universe u

theorem quinticGaloisOfRoots {L : Type*} [Field L] [Algebra ℚ_[2] L]
    [FiniteDimensional ℚ_[2] L] (hd : Module.finrank ℚ_[2] L = 5)
    (r : Fin 5 → L) (hi : Function.Injective r) (hr : ∀ i, r i ^ 5 = r i ^ 3 + 1) :
    IsGalois ℚ_[2] L := by
  classical
  let f := descentQuintic ℚ_[2]
  have hm : f.map (algebraMap ℚ_[2] L) = descentQuintic L := by simp [f, descentQuintic]
  have hroot (i : Fin 5) : r i ∈ (descentQuintic L).roots := by
    apply (mem_roots (descentQuinticMonic L).ne_zero).mpr
    simp [IsRoot, descentQuintic, hr]
  have : f.IsSplittingField ℚ_[2] L := by
    rw [isSplittingField_iff_intermediateField, hm]
    constructor
    · apply splits_iff_card_roots.mpr
      apply le_antisymm (card_roots' _)
      have hs : Finset.univ.image r ⊆ (descentQuintic L).roots.toFinset := by
        intro a ha
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        exact Multiset.mem_toFinset.mpr (hroot i)
      have hc := (Finset.card_le_card hs).trans (Multiset.toFinset_card_le _)
      simpa [Finset.card_image_of_injective _ hi, descentQuinticDegree] using hc
    · have := IntermediateField.isSimpleOrder_of_finrank_prime ℚ_[2] L
        (by rw [hd]; decide)
      refine (eq_bot_or_eq_top _).resolve_left ?_
      intro hb
      have ha : r 0 ∈ f.rootSet L := by
        rw [mem_rootSet]
        exact ⟨(descentQuinticMonic _).ne_zero, by simp [f, descentQuintic, hr]⟩
      obtain ⟨a,ha⟩ := IntermediateField.adjoin_eq_bot_iff.mp hb ha
      change algebraMap ℚ_[2] L a = r 0 at ha
      apply quinticNoTwoRoot a
      apply (algebraMap ℚ_[2] L).injective
      rw [map_pow, map_add, map_pow, map_one, ha, hr]
  exact { to_isSeparable := by infer_instance, to_normal := Normal.of_isSplittingField f }

theorem quinticResidueRoots {k : Type*} [Field k] [Fintype k]
    (hc : Fintype.card k = 32) (h2 : (2 : k) = 0) (t : k) (ht : t^5 = t^3 + 1) :
    ∃ r : Fin 5 → k, Function.Injective r ∧ ∀ i, r i ^ 5 = r i ^ 3 + 1 := by
  have ht0 : t ≠ 0 := by intro e; simp [e] at ht
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  have ho : orderOf t = 31 := by
    apply orderOf_eq_prime
    · simpa [hc] using FiniteField.pow_card_sub_one_eq_one t ht0
    · intro e; simp [e] at ht
  refine ⟨fun i => t ^ (2 ^ i.val), ?_, ?_⟩
  · intro i j he
    have hlt : ∀ i : Fin 5, 2 ^ i.val < 31 := by decide
    apply (by decide : ∀ i j : Fin 5, 2 ^ i.val = 2 ^ j.val → i = j) i j
    exact pow_injOn_Iio_orderOf (x := t) (by simpa [ho] using hlt i)
      (by simpa [ho] using hlt j) he
  · have h (n : ℕ) : (t ^ (2 ^ n)) ^ 5 = (t ^ (2 ^ n)) ^ 3 + 1 := by
      induction n with
      | zero => simpa using ht
      | succ n ih =>
        rw [pow_succ (2 : ℕ) n, pow_mul t, ← pow_mul (t ^ (2 ^ n)) 2 5, Nat.mul_comm 2 5,
          pow_mul (t ^ (2 ^ n)) 5 2, ih, ← pow_mul (t ^ (2 ^ n)) 2 3, Nat.mul_comm 2 3,
          pow_mul (t ^ (2 ^ n)) 3 2, add_sq, h2]
        ring
    exact fun i => h i.val

theorem quinticHenselRoots {O k : Type u} [CommRing O]
    [HenselianLocalRing O] [Field k] [Fintype k] (q : O →+* k)
    (hs : Function.Surjective q) (hc : Fintype.card k = 32) (h2 : (2 : k) = 0)
    (t : k) (ht : t^5 = t^3 + 1) :
    ∃ r : Fin 5 → O, Function.Injective r ∧ ∀ i, r i ^ 5 = r i ^ 3 + 1 := by
  obtain ⟨r,hi,hr⟩ := quinticResidueRoots hc h2 t ht
  have lift (i : Fin 5) : ∃ a : O, (descentQuintic O).IsRoot a ∧ q a = r i := by
    have H := (HenselianLocalRing.TFAE O).out 1 3
    refine H.mp (inferInstance : HenselianLocalRing O) q hs (descentQuintic O)
      (descentQuinticMonic O) (r i) ?_ ?_
    · simp [descentQuintic, hr]
    · have h5 : (5 : k) = 1 := by linear_combination 2 * h2
      have h3 : (3 : k) = 1 := by linear_combination h2
      intro e
      norm_num [descentQuintic, derivative_X_pow] at e
      rw [map_ofNat, map_ofNat, h5, h3] at e
      have hx := hr i
      apply one_ne_zero (α := k)
      linear_combination r i * e - hx
  choose a ha he using lift
  refine ⟨a,fun i j e => hi ((he i).symm.trans ((congrArg q e).trans (he j))),fun i => ?_⟩
  have h := ha i
  simp [IsRoot, descentQuintic] at h
  linear_combination h

theorem descentCompletionGaloisOfReduction [HenselianLocalRing DescentLocalIntegers] [Algebra ℚ_[2] DescentCompletion]
    (localReduction : DescentLocalIntegers →+* DescentResidue)
    (localReductionSurjective : Function.Surjective localReduction)
    (hd : Module.finrank ℚ_[2] DescentCompletion = 5) :
    IsGalois ℚ_[2] DescentCompletion := by
  let _ : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  let j := localReduction.comp (algebraMap DescentIntegers DescentLocalIntegers)
  have h2 : (2 : DescentResidue) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (AdjoinRoot.of (descentQuintic (ZMod 2))) (by decide : (2 : ZMod 2) = 0)
  obtain ⟨r,hi,hr⟩ := quinticHenselRoots localReduction localReductionSurjective
    descentResidueFintypeCard h2 (j integralTheta) (by simpa using congrArg j integralThetaRelation)
  apply quinticGaloisOfRoots hd (fun i => (r i).val)
  · exact fun _ _ e => hi (Subtype.ext e)
  · intro i
    exact congrArg (fun x : DescentLocalIntegers => x.val) (hr i)

end
end Q484.Curve



