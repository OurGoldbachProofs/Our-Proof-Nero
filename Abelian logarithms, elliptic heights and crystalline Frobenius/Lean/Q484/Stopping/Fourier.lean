import Mathlib

namespace Q484.Stopping

/- Lines 277–282, 1236. Use Multiplicative S₀ for G. Index the frequency
fibres by their distinct restrictions χ and enumerate each by Fin m.
J c i j is the jet of node j in fibre c, including the factorial divisor. -/
variable {G C K : Type*} [Group G] [Fintype G] [Field K] {m : ℕ}

noncomputable def fourierJet (χ : C → G →* Kˣ)
    (J : C → Matrix (Fin m) (Fin m) K) : Matrix (G × Fin m) (C × Fin m) K :=
  Matrix.of fun x y => (χ y.1 x.1 : K) * J y.1 x.2 y.2

noncomputable def fourierJetInv (χ : C → G →* Kˣ)
    (L : C → Matrix (Fin m) (Fin m) K) : Matrix (C × Fin m) (G × Fin m) K :=
  Matrix.of fun y x => ((Fintype.card G : K)⁻¹ * (χ y.1 x.1 : K)⁻¹) * L y.1 y.2 x.2

theorem fourierJet_orthogonality (a b : G →* Kˣ) (h : a ≠ b) :
    ∑ g : G, (a g : K)⁻¹ * (b g : K) = 0 := by
  have hex : ∃ t : G, (a t : K) ≠ (b t : K) := by
    by_contra! he
    exact h (MonoidHom.ext fun t => Units.ext (he t))
  obtain ⟨t, ht⟩ := hex
  have hn : (a t : K)⁻¹ * (b t : K) ≠ 1 := by
    intro he
    apply ht
    calc
      (a t : K) = (a t : K) * ((a t : K)⁻¹ * (b t : K)) := by rw [he, mul_one]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), one_mul]
  have he : (a t : K)⁻¹ * (b t : K) * (∑ g : G, (a g : K)⁻¹ * (b g : K)) =
      ∑ g : G, (a g : K)⁻¹ * (b g : K) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ ?_
    intro g
    change _ = (a (t * g) : K)⁻¹ * (b (t * g) : K)
    simp only [map_mul, Units.val_mul, mul_inv_rev]
    ring
  exact (mul_eq_zero.mp (show ((a t : K)⁻¹ * (b t : K) - 1) *
      (∑ g : G, (a g : K)⁻¹ * (b g : K)) = 0 by
        rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem fourierJet_leftInverse [CharZero K] [DecidableEq C]
    (χ : C → G →* Kˣ) (J L : C → Matrix (Fin m) (Fin m) K)
    (hχ : Function.Injective χ) (hL : ∀ c, L c * J c = 1) :
    fourierJetInv χ L * fourierJet χ J = 1 := by
  ext ⟨c, j⟩ ⟨d, k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ((Fintype.card G : K)⁻¹ * (∑ g : G, (χ c g : K)⁻¹ * (χ d g : K))) *
        (L c * J d) j k := by
      rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [fourierJetInv, fourierJet, Matrix.of_apply]
      ring
    _ = _ := by
      by_cases e : c = d
      · subst d
        have hn : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        simp [hn, hL, Matrix.one_apply]
      · simp [fourierJet_orthogonality (χ c) (χ d) (fun he => e (hχ he)), e]

end Q484.Stopping


