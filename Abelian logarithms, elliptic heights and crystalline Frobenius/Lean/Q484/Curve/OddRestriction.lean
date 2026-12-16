import Q484.Curve.KummerNatural

namespace Q484.Curve
noncomputable section

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [FiniteDimensional K F]

/-- The norm retracts restriction on square classes for an odd degree extension. -/
def normOnClasses (K F : Type*) [Field K] [Field F] [Algebra K F]
    [FiniteDimensional K F] : UnitClasses F →ₗ[ZMod 2] UnitClasses K :=
  onModTwo (Units.map (Algebra.norm K : F →* K)).toAdditive

theorem normOnClasses_odd (h : Odd (Module.finrank K F)) (u : UnitClasses K) :
    normOnClasses K F (unitClassMap (algebraMap K F) u) = u := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  have hn : Units.map (Algebra.norm K : F →* K)
      (Units.map (algebraMap K F).toMonoidHom a.toMul) =
      a.toMul ^ Module.finrank K F := by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val]
    change Algebra.norm K (algebraMap K F (a.toMul : K)) = (a.toMul : K) ^ Module.finrank K F
    rw [Algebra.norm_algebraMap]
  change (unitProjection K (Units.map (Algebra.norm K : F →* K)
    (Units.map (algebraMap K F).toMonoidHom a.toMul))).toAdd =
    (unitProjection K a.toMul).toAdd
  obtain ⟨m,hm⟩ := h
  rw [hn, map_pow, hm, pow_add, pow_mul, unitClasses_expTwo, one_pow, one_mul, pow_one]

theorem oddRestriction (h : Odd (Module.finrank K F)) :
    Function.Injective (unitClassMap (algebraMap K F)) :=
  Function.LeftInverse.injective (normOnClasses_odd h)

theorem twoAdicRestriction {L : Type*} [Field L] [Algebra ℚ_[2] L]
    [FiniteDimensional ℚ_[2] L] (h : Module.finrank ℚ_[2] L = 5) :
    Function.Injective (unitClassMap (algebraMap ℚ_[2] L)) :=
  oddRestriction (by rw [h]; exact ⟨2,rfl⟩)

private theorem spanAtFirst (M : Type*) [Field M] [CharZero M] (z : M) (h : z^5 = z^3+1) :
      pointFirstSpan z h (1,0) =
        (unitProjection M (Units.mk0 z (firstFactors z h).1)).toAdd := by
    simp [pointFirstSpan, firstClasses (unitProjection M) z h]
private theorem spanAtSecond (M : Type*) [Field M] [CharZero M] (z : M) (h : z^5 = z^3+1) :
      pointFirstSpan z h (0,1) =
        (unitProjection M (Units.mk0 (z-1) (firstFactors z h).2.1)).toAdd := by
    simp [pointFirstSpan, secondClasses (unitProjection M) unitClasses_expTwo z h]

theorem pointFirstSpan_map {L : Type*} [Field L] [CharZero L]
    (ι : DescentField →+* L) (s : L) (hs : s^5 = s^3 + 1) (e : ι descentTheta = s) :
    (unitClassMap ι).comp (pointFirstSpan descentTheta descentThetaRelation) =
      pointFirstSpan s hs := by
  have hu : Units.map ι.toMonoidHom (Units.mk0 descentTheta
      (firstFactors descentTheta descentThetaRelation).1) =
      Units.mk0 s (firstFactors s hs).1 := Units.ext e
  have hv : Units.map ι.toMonoidHom (Units.mk0 (descentTheta-1)
      (firstFactors descentTheta descentThetaRelation).2.1) =
      Units.mk0 (s-1) (firstFactors s hs).2.1 := by
    apply Units.ext
    change ι (descentTheta - 1) = s - 1
    rw [map_sub, e, map_one]
  apply LinearMap.ext
  rintro ⟨a,b⟩
  have decomp : (a,b) = a.val • ((1,0) : ZMod 2 × ZMod 2) + b.val • ((0,1) : ZMod 2 × ZMod 2) := by
    ext <;> simp [nsmul_eq_mul]
  rw [decomp]
  simp only [LinearMap.comp_apply, map_add, map_nsmul, spanAtFirst, spanAtSecond, unitClassMap_mk, hu, hv]

theorem localPointFirstSpan {L O R k : Type*} [Field L] [CharZero L]
    [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O L] [IsFractionRing O L] [CommRing R] [Field k] [Fintype k]
    (ι : DescentField →+* L) (q : O →+* R) (ρ : R →+* k) (card : Fintype.card k = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (e : ι descentTheta = algebraMap O L t) :
    Function.Injective ((unitClassMap ι).comp
      (pointFirstSpan descentTheta descentThetaRelation)) := by
  have hs : (algebraMap O L t)^5 = (algebraMap O L t)^3 + 1 := by
    simpa using congrArg (algebraMap O L) ht
  rw [pointFirstSpan_map ι _ hs e]
  exact pointFirstSpan_injective q ρ card surj four two nz t ht hs

end
end Q484.Curve

