import Q484.Curve.LocalCompletion
namespace Q484.Curve
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
noncomputable section

private theorem val_embed (x : DescentField) :
    Valued.v (algebraMap DescentField DescentCompletion x) =
      descentTwoPlace.valuation DescentField x :=
  valuedAdicCompletion_eq_valuation' (v := descentTwoPlace) x

theorem localTwoSmall : Valued.v (2 : DescentCompletion) < 1 := by
  have h := (descentTwoPlace.valuation_lt_one_iff_mem (K := DescentField) 2).mpr
    (show (2 : DescentIntegers) ∈ Ideal.span {(2 : DescentIntegers)} from
      Ideal.subset_span (Set.mem_singleton _))
  have hs := (val_embed _).trans_lt h
  change Valued.v (algebraMap DescentField DescentCompletion
    (algebraMap DescentIntegers DescentField 2)) < 1 at hs
  rw [map_ofNat, map_ofNat] at hs
  exact hs

theorem localApprox (x : DescentLocalIntegers) :
    ∃ a : DescentIntegers, (2 : DescentLocalIntegers) ∣
      algebraMap DescentIntegers DescentLocalIntegers a - x := by
  let j := algebraMap DescentField DescentCompletion
  let U := {z : DescentCompletion | (z - x.val) / 2 ∈
    descentTwoPlace.adicCompletionIntegers DescentField}
  have op : IsOpen U :=
    (Valued.isOpen_valuationSubring DescentCompletion).preimage
      ((continuous_id.sub continuous_const).div_const _)
  have xm : x.val ∈ U := by simp [U]
  obtain ⟨y, hy⟩ := (denseRange_algebraMap DescentField descentTwoPlace).exists_mem_open
    op ⟨_,xm⟩
  have two : Valued.v (2 : DescentCompletion) ≠ 0 := by simp
  have hy' : Valued.v (j y - x.val) ≤ Valued.v (2 : DescentCompletion) := by
    change Valued.v ((j y - x.val) / 2) ≤ 1 at hy
    rwa [map_div₀, div_le_one₀ (pos_of_ne_zero two)] at hy
  have yi : descentTwoPlace.valuation DescentField y ≤ 1 := by
    rw [← val_embed]
    have hh := (Valued.v.map_add (j y - x.val) x.val).trans
        (max_le (hy'.trans localTwoSmall.le) x.property)
    rw [sub_add_cancel] at hh
    exact hh
  obtain ⟨a,ha⟩ := descentTwoPlace.exists_valuation_sub_lt_of_integer yi (Units.mk0 _ two)
  rw [← val_embed, map_sub] at ha
  let d := algebraMap DescentIntegers DescentLocalIntegers a - x
  have hd : Valued.v d.val ≤ Valued.v (2 : DescentCompletion) := by
    change Valued.v (j (algebraMap DescentIntegers DescentField a) - x.val) ≤ _
    rw [← sub_add_sub_cancel _ (j y) x.val]
    exact (Valued.v.map_add _ _).trans (max_le ha.le hy')
  refine ⟨a, ⟨d.val / 2, ?_⟩, ?_⟩
  · change Valued.v (d.val / 2) ≤ 1
    rwa [map_div₀, div_le_one₀ (pos_of_ne_zero two)]
  · apply Subtype.ext
    change d.val = (2 : DescentCompletion) * (d.val / 2)
    exact (mul_div_cancel₀ _ (by norm_num : (2 : DescentCompletion) ≠ 0)).symm


abbrev LocalModTwo := DescentLocalIntegers ⧸ Ideal.span {(2 : DescentLocalIntegers)}

theorem localTwoNonunit : ¬IsUnit (2 : DescentLocalIntegers) := by
  intro h
  have he := adicCompletionIntegers.isUnit_iff_valued_eq_one.mp h
  have e : (↑(2 : DescentLocalIntegers) : DescentCompletion) = 2 :=
    map_ofNat (algebraMap DescentLocalIntegers DescentCompletion) 2
  rw [e] at he
  exact localTwoSmall.ne he

instance : Nontrivial LocalModTwo :=
  Ideal.Quotient.nontrivial_iff.mpr (by rw [Ne, Ideal.span_singleton_eq_top]; exact localTwoNonunit)

def localTwoMap : IntegersModTwo →+* LocalModTwo :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp
      (algebraMap DescentIntegers DescentLocalIntegers)) (by
    intro x hx
    change Ideal.Quotient.mk _ (algebraMap DescentIntegers DescentLocalIntegers x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    simpa only [map_ofNat] using map_dvd (algebraMap DescentIntegers DescentLocalIntegers)
      (Ideal.mem_span_singleton.mp hx))

def localTwoEquiv : IntegersModTwo ≃+* LocalModTwo :=
  RingEquiv.ofBijective localTwoMap (by
    constructor
    · have h := (localTwoMap.comp residueIntegerEquiv.toRingHom).injective
      intro x y hxy
      obtain ⟨a,rfl⟩ := residueIntegerEquiv.surjective x
      obtain ⟨b,rfl⟩ := residueIntegerEquiv.surjective y
      have he : a = b := h hxy
      exact congrArg residueIntegerEquiv he
    · intro u
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
      obtain ⟨a,ha⟩ := localApprox x
      refine ⟨Ideal.Quotient.mk _ a, ?_⟩
      change Ideal.Quotient.mk _ (algebraMap DescentIntegers DescentLocalIntegers a) = _
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha))

def localReduction : DescentLocalIntegers →+* DescentResidue :=
  (localTwoEquiv.symm.trans residueIntegerEquiv.symm).toRingHom.comp (Ideal.Quotient.mk _)

theorem localReductionSurjective : Function.Surjective localReduction :=
  (localTwoEquiv.symm.trans residueIntegerEquiv.symm).surjective.comp
    Ideal.Quotient.mk_surjective

theorem localReductionZero (x : DescentLocalIntegers) : localReduction x = 0 ↔ 2 ∣ x := by
  let e := localTwoEquiv.symm.trans residueIntegerEquiv.symm
  change e (Ideal.Quotient.mk _ x) = 0 ↔ _
  rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

def localFromFour : (DescentLocalIntegers ⧸ Ideal.span {(4 : DescentLocalIntegers)}) →+*
    DescentResidue :=
  Ideal.Quotient.lift _ localReduction (by
    intro x hx
    rw [localReductionZero]
    exact dvd_trans (show (2 : DescentLocalIntegers) ∣ 4 from ⟨2, by norm_num⟩)
      (Ideal.mem_span_singleton.mp hx))

theorem completionPointFirstSpan :
    Function.Injective ((unitClassMap (algebraMap DescentField DescentCompletion)).comp
      (pointFirstSpan descentTheta descentThetaRelation)) := by
  exact localPointFirstSpan _ (Ideal.Quotient.mk _) localFromFour descentResidueFintypeCard
    Ideal.Quotient.mk_surjective
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
    localReductionZero (by norm_num)
    (algebraMap DescentIntegers DescentLocalIntegers integralTheta)
    (by simpa using congrArg (algebraMap DescentIntegers DescentLocalIntegers) integralThetaRelation) rfl

end
end Q484.Curve




