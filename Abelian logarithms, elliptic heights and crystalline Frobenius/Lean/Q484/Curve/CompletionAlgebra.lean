import Q484.Curve.LocalCompletion

namespace Q484.Curve
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum UniformSpace
noncomputable section

private def rationalTwoPlace : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨2, Nat.prime_two⟩

private theorem rationalTwoLiesOver :
    descentTwoPlace.asIdeal.LiesOver rationalTwoPlace.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under_def]
  apply rationalTwoPlace.isMaximal.eq_of_le
    (Ideal.IsPrime.comap (algebraMap ℤ DescentIntegers) (K := descentTwoPlace.asIdeal)).ne_top
  change Ideal.map (Rat.IsIntegralClosure.intEquiv ℤ).symm
    (Ideal.span {(2 : ℤ)}) ≤ _
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, Ideal.span_singleton_le_iff_mem,
    Ideal.mem_comap, map_ofNat]
  exact Ideal.subset_span (Set.mem_singleton _)

set_option maxHeartbeats 800000 in
private theorem completionHomExists :
    ∃ f : ℚ_[2] →+* DescentCompletion, Continuous f := by
  let := rationalTwoLiesOver
  let j := algebraMap (WithVal (rationalTwoPlace.valuation ℚ))
    (WithVal (descentTwoPlace.valuation DescentField))
  have hj : Continuous j :=
    (uniformContinuous_algebraMap_liesOver ℚ DescentField rationalTwoPlace descentTwoPlace).continuous
  let g := Completion.coeRingHom.comp j
  have hg : Continuous g := (Completion.continuous_coe _).comp hj
  let G := Completion.extensionHom g hg
  have hG : Continuous G := Completion.continuous_extension
  let e : ℚ_[2] ≃A[ℚ] rationalTwoPlace.adicCompletion ℚ :=
    Padic.adicCompletionEquiv ℤ ⟨2, Nat.prime_two⟩
  let a := adicCompletion.equiv ℚ rationalTwoPlace
  let b := (adicCompletion.equiv DescentField descentTwoPlace).symm
  have ha : Continuous a := adicCompletion.continuous_toCompletion ℚ rationalTwoPlace
  have hb : Continuous b := adicCompletion.continuous_ofCompletion DescentField descentTwoPlace
  exact ⟨b.toRingHom.comp (G.comp (a.toRingHom.comp e.toAlgEquiv.toRingEquiv.toRingHom)),
    hb.comp (hG.comp (ha.comp e.continuous))⟩

instance descentCompletionAlgebra : Algebra ℚ_[2] DescentCompletion :=
  completionHomExists.choose.toAlgebra

instance descentCompletionContinuousSMul : ContinuousSMul ℚ_[2] DescentCompletion where
  continuous_smul := by
    have h : Continuous (algebraMap ℚ_[2] DescentCompletion) := completionHomExists.choose_spec
    simp only [Algebra.smul_def]
    exact (h.comp continuous_fst).mul continuous_snd

end
end Q484.Curve
