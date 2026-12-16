import Q484.PositiveSection.ZeroDiscPresentation

namespace Q484.PositiveSection
open Q484.Local MvPolynomial
set_option maxHeartbeats 2200000

private theorem zeroDiscArchSum {F I R : Type} [Field F] [NumberField F]
    [Fintype I] [Fintype R] (ψ : F →+* ℂ) (W P : R → MvPolynomial I F)
    (d : ℕ) (G H : ℝ) (hd : ∀ r, (W r).totalDegree ≤ d)
    (hw : ∀ r m, ‖ψ ((W r).coeff m)‖ ≤ Real.exp G)
    (hp : ∀ r m, ‖ψ ((P r).coeff m)‖ ≤ Real.exp H) (m : I →₀ ℕ) :
    ‖ψ ((∑ r, W r * P r).coeff m)‖ ≤
      Real.exp (G + H + Real.log (((Fintype.card R : ℝ) + 1) *
        ((d : ℝ) + 1) ^ Fintype.card I)) := by
  classical
  let M := ((d : ℝ) + 1) ^ Fintype.card I
  let L := ((Fintype.card R : ℝ) + 1) * M
  have hm : 1 ≤ M := one_le_pow₀ (by simp)
  have hl : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by simp) hm
  rw [coeff_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have step (r : R) : ‖ψ ((W r * P r).coeff m)‖ ≤ M * Real.exp (G + H) := by
    conv_lhs => rw [MvPolynomial.as_sum (W r), Finset.sum_mul, coeff_sum, map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hc : ((W r).support.card : ℝ) ≤ M := by
      unfold M
      exact_mod_cast Q484.Tensor.joint_support_card (W r) (hd r)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum ?_
    intro n _
    rw [coeff_monomial_mul']
    split
    · rw [map_mul, norm_mul, Real.exp_add]
      exact mul_le_mul (hw r n) (hp r _) (norm_nonneg _) (Real.exp_pos _).le
    · rw [map_zero, norm_zero]
      exact (Real.exp_pos _).le
  refine (Finset.sum_le_sum (fun r _ => step r)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.exp_add (G + H) (Real.log L),
    Real.exp_log (zero_lt_one.trans_le hl), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hm))
    (Real.exp_pos _).le

theorem zeroDiscArch {F U ρ : Type} [Field F] [NumberField F] [Fintype ρ] {n l : ℕ}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (A J : ℕ)
    (P : U → ↥(discIndices l (A+J)) → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (H : ℝ) (hc : ∀ ψ : F →+* ℂ, ∀ u k m, ‖ψ ((P u k).coeff m)‖ ≤ Real.exp H) :
    ∀ ψ : F →+* ℂ, ∀ (t : U × ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ))) m,
      ‖ψ ((zeroDiscPoly h A J Sum.inl (P t.1) t.2.1 t.2.2).coeff m)‖ ≤
        Real.exp (zeroDiscHeight ρ n l A J H) := by
  classical
  intro ψ t m
  let R := ↥(discIndices l (A+J)) × ↥(discIndices n A)
  let i : Unit → Unit ⊕ (Option (Fin n) × ρ) := Sum.inl
  let W := fun r : R =>
    (discWeight h (X () : MvPolynomial Unit F) r.1.val t.2.1 r.2.val).coeff t.2.2
  refine zeroDiscArchSum ψ (fun r => rename i (W r)) (fun r => P t.1 r.1)
    (A+J) (Real.log ((2*(n:ℝ)+3)^(A+J))) H ?_ ?_ (fun r => hc ψ t.1 r.1) m
  · intro r
    exact (totalDegree_rename_le _ _).trans ((discWeight_degree (F := F) h r.1.val
      t.2.1 r.2.val t.2.2).trans ((mem_discIndices _ _ _).mp r.1.property))
  intro r a
  by_cases hz : (rename i (W r)).coeff a = 0
  · rw [hz, map_zero, norm_zero]
    exact (Real.exp_pos _).le
  obtain ⟨c,rfl,_⟩ := coeff_rename_ne_zero i (W r) a hz
  rw [coeff_rename_mapDomain i (show Function.Injective i from Sum.inl_injective)]
  let z := ((discWeight h (X () : MvPolynomial Unit ℤ) r.1.val t.2.1 r.2.val).coeff
    t.2.2).coeff c
  have he : (z : F) = (W r).coeff c := by
    change (Int.castRingHom F) (((discWeight h (X () : MvPolynomial Unit ℤ)
      r.1.val t.2.1 r.2.val).coeff t.2.2).coeff c) = _
    unfold W
    rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, discWeight_map, MvPolynomial.map_X]
  have hb : z.natAbs ≤ (2*n+3)^(A+J) :=
    (discWeight_natAbs h r.1.val t.2.1 r.2.val t.2.2 c).trans
      (Nat.pow_le_pow_right (by omega) ((mem_discIndices _ _ _).mp r.1.property))
  rw [← he, map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast, Real.exp_log (by positivity)]
  exact_mod_cast hb

#print axioms zeroDiscArch
end Q484.PositiveSection
