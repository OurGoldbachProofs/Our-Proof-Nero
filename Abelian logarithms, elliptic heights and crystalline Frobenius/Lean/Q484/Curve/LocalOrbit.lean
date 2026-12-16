import Q484.Curve.Quintic

namespace Q484.Curve
noncomputable section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]

theorem localFiveGenerator (hd : Module.finrank K L = 5) :
    ∃ σ : L ≃ₐ[K] L, orderOf σ = 5 := by
  have hc : Nat.card (L ≃ₐ[K] L) = 5 := (IsGalois.card_aut_eq_finrank K L).trans hd
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact exists_prime_orderOf_dvd_card' 5 (by rw [hc])

theorem localPowersBijective (hd : Module.finrank K L = 5)
    {σ : L ≃ₐ[K] L} (ho : orderOf σ = 5) :
    Function.Bijective (fun j : Fin 5 => σ ^ j.val) := by
  classical
  let _ := Fintype.ofFinite (L ≃ₐ[K] L)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, ?_⟩
  · intro i j he
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) _ _ he
    · simp [ho]
    · simp [ho]
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]

theorem localFixedFive (hd : Module.finrank K L = 5)
    {σ : L ≃ₐ[K] L} (ho : orderOf σ = 5) (x : L) :
    σ x = x ↔ x ∈ Set.range (algebraMap K L) := by
  rw [IsGalois.mem_range_algebraMap_iff_fixed]
  refine ⟨fun hx τ => ?_, fun h => h σ⟩
  obtain ⟨j,rfl⟩ := (localPowersBijective hd ho).surjective τ
  have step (m : ℕ) : (σ ^ m) x = x := by
    induction m with
    | zero => rw [pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ]
      change (σ ^ m) (σ x) = x
      rw [hx, ih]
  exact step _

theorem localFiveOrbit (hd : Module.finrank K L = 5)
    {σ : L ≃ₐ[K] L} (ho : orderOf σ = 5) {x : L}
    (hx : x ∉ Set.range (algebraMap K L)) :
    Function.Injective (fun j : Fin 5 => (σ ^ j.val) x) := by
  intro i j he
  let τ := (σ ^ j.val)⁻¹ * σ ^ i.val
  have hf : τ x = x := by
    change (σ ^ j.val).symm ((σ ^ i.val) x) = x
    rw [show (σ ^ i.val) x = (σ ^ j.val) x from he, AlgEquiv.symm_apply_apply]
  by_contra hij
  have hn : τ ≠ 1 := by
    intro e
    exact hij ((localPowersBijective hd ho).injective (inv_mul_eq_one.mp e).symm)
  have hcard : Nat.card (L ≃ₐ[K] L) = 5 := (IsGalois.card_aut_eq_finrank K L).trans hd
  have hp : τ ^ Nat.card (L ≃ₐ[K] L) = 1 := pow_card_eq_one'
  rw [hcard] at hp
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact hx ((localFixedFive hd (orderOf_eq_prime hp hn) x).mp hf)

theorem localFiveRoots (hd : Module.finrank K L = 5)
    (hn : ∀ a : K, a^5 ≠ a^3+1) {x : L} (hx : x^5 = x^3+1) :
    ∃ σ : L ≃ₐ[K] L, orderOf σ = 5 ∧
      Function.Injective (fun j : Fin 5 => (σ ^ j.val) x) ∧
      ∀ j : Fin 5, ((σ ^ j.val) x)^5 = ((σ ^ j.val) x)^3 + 1 := by
  obtain ⟨σ,ho⟩ := localFiveGenerator hd
  refine ⟨σ,ho,localFiveOrbit hd ho ?_,fun j => ?_⟩
  · rintro ⟨a,rfl⟩
    apply hn a
    apply (algebraMap K L).injective
    simpa using hx
  · simpa using congrArg (σ ^ j.val) hx

open Polynomial

theorem quinticNoTwoRoot (a : ℚ_[2]) : a^5 ≠ a^3+1 := by
  intro ha
  have hi : IsIntegral ℤ_[2] a := by
    refine ⟨descentQuintic ℤ_[2], descentQuinticMonic _, ?_⟩
    simp [descentQuintic, ha]
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have he : z^5 = z^3+1 := by
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    rw [map_pow, map_add, map_pow, map_one, hz, ha]
  have hr : (PadicInt.toZMod z)^5 = (PadicInt.toZMod z)^3+1 := by
    simpa using congrArg PadicInt.toZMod he
  exact (by decide : ∀ y : ZMod 2, y^5 ≠ y^3+1) _ hr

theorem localTwoFiveRoots {F : Type*} [Field F] [Algebra ℚ_[2] F]
    [FiniteDimensional ℚ_[2] F] [IsGalois ℚ_[2] F]
    (hd : Module.finrank ℚ_[2] F = 5) {x : F} (hx : x^5 = x^3+1) :
    ∃ σ : F ≃ₐ[ℚ_[2]] F, orderOf σ = 5 ∧
      Function.Injective (fun j : Fin 5 => (σ ^ j.val) x) ∧
      ∀ j : Fin 5, ((σ ^ j.val) x)^5 = ((σ ^ j.val) x)^3 + 1 :=
  localFiveRoots hd quinticNoTwoRoot hx

end
end Q484.Curve
