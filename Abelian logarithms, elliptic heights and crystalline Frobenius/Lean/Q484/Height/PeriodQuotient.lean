import Q484.Height.BettiBasis

namespace Q484.Height
noncomputable section

variable {V A : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup A]
  (exp : V →+ A) (Λ : ℤ × ℤ →+ V)
  (hexp : Function.Surjective exp) (hinj : Function.Injective Λ)
  (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v) (N : ℕ) (hn : N ≠ 0)

include hn in
private theorem period_mul_div (v : V) : N • ((N : ℚ)⁻¹ • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    one_smul]

include hn in
private theorem period_div_mul (v : V) : (N : ℚ)⁻¹ • (N • v) = v := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn),
    one_smul]

/-- Division of integral periods on the universal covering group. -/
def periodProjection : ℤ × ℤ →+ killedBy N A where
  toFun z := ⟨exp ((N : ℚ)⁻¹ • Λ z), by
    change N • exp ((N : ℚ)⁻¹ • Λ z) = 0
    rw [← map_nsmul, period_mul_div N hn]
    exact (exactness _).mpr ⟨z, rfl⟩⟩
  map_zero' := by
    apply Subtype.ext
    change exp ((N : ℚ)⁻¹ • Λ 0) = 0
    simp
  map_add' x y := by
    apply Subtype.ext
    change exp ((N : ℚ)⁻¹ • Λ (x + y)) =
      exp ((N : ℚ)⁻¹ • Λ x) + exp ((N : ℚ)⁻¹ • Λ y)
    rw [map_add, smul_add, map_add]

include hexp in
theorem periodProjection_surjective :
    Function.Surjective (periodProjection exp Λ exactness N hn) := by
  intro x
  obtain ⟨v, hv⟩ := hexp x.val
  have hz : exp (N • v) = 0 := by
    rw [map_nsmul, hv]
    exact x.property
  obtain ⟨z, h⟩ := (exactness _).mp hz
  refine ⟨z, Subtype.ext ?_⟩
  change exp ((N : ℚ)⁻¹ • Λ z) = x.val
  rw [h, period_div_mul N hn, hv]

include hinj in
theorem periodProjection_ker (z : ℤ × ℤ) :
    periodProjection exp Λ exactness N hn z = 0 ↔ ∃ w : ℤ × ℤ, z = N • w := by
  constructor
  · intro h
    have hz : exp ((N : ℚ)⁻¹ • Λ z) = 0 := congrArg Subtype.val h
    obtain ⟨w, hw⟩ := (exactness _).mp hz
    refine ⟨w, hinj ?_⟩
    rw [map_nsmul, hw, period_mul_div N hn]
  · rintro ⟨w, rfl⟩
    apply Subtype.ext
    change exp ((N : ℚ)⁻¹ • Λ (N • w)) = 0
    rw [map_nsmul, period_div_mul N hn]
    exact (exactness _).mpr ⟨w, rfl⟩

def periodBasis : killedBy N A ≃+ (ZMod N × ZMod N) :=
  bettiBasis N (periodProjection exp Λ exactness N hn)
    (periodProjection_surjective exp Λ hexp exactness N hn)
    (periodProjection_ker exp Λ hinj exactness N hn)

theorem periodBasis_symm_fst :
    ((periodBasis exp Λ hexp hinj exactness N hn).symm (1,0)).val =
      exp ((N : ℚ)⁻¹ • Λ (1,0)) := by
  rw [periodBasis, bettiBasis_symm_fst]
  rfl

theorem periodBasis_symm_snd :
    ((periodBasis exp Λ hexp hinj exactness N hn).symm (0,1)).val =
      exp ((N : ℚ)⁻¹ • Λ (0,1)) := by
  rw [periodBasis, bettiBasis_symm_snd]
  rfl

end
end Q484.Height
