import Q484.Mixed.CharacterLayer
import Q484.Mixed.ExpLayerIntegral

namespace Q484.Mixed
open MvPolynomial NumberField IsDedekindDomain

/-- The root-of-unity factor has absolute value one at every finite place.
The sole denominator needed in degree h is N^h h!. -/
theorem characterLayer_finite {F I T : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype T] (j : ℕ) {N : ℕ} (hN : N ≠ 0)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (a : T → ℤ) (h : ℕ)
    (d : (I ⊕ T) →₀ ℕ) (l : FinitePlace F) :
    l ((characterLayer I j N ζ a h).coeff d) ≤
      (l ((N : F) ^ h * (h.factorial : F)))⁻¹ := by
  have hu (i : T) : l (ζ i : F) = 1 := by
    apply (pow_left_inj₀ (l.val.pos (ζ i).ne_zero).le zero_le_one hN).mp
    rw [← map_pow, hζ, map_one, one_pow]
  have ht : l (∏ i, (ζ i : F) ^ a i) = 1 := by
    simp only [map_prod, map_zpow₀, hu, one_zpow, Finset.prod_const_one]
  have hd : 0 < l ((N : F) ^ h * (h.factorial : F)) :=
    l.val.pos (mul_ne_zero (pow_ne_zero h (Nat.cast_ne_zero.mpr hN))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)))
  obtain ⟨z, hz⟩ := expLayer_coeff_nat F j hN (Sum.elim (fun _ : I => 0) a) h d
  rw [characterLayer, coeff_C_mul, map_mul, ht, one_mul, ← one_div,
    le_div_iff₀ hd, mul_comm, ← map_mul, hz]
  have hna : IsNonarchimedean l := fun x y => map_add_le_max l x y
  exact hna.apply_intCast_le_one (by simp) (map_one l) (fun x => l.val.map_neg x)

end Q484.Mixed
