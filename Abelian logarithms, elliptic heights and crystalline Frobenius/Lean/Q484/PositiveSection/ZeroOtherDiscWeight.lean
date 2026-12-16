import Q484.Local.DiscMass
import Q484.Local.DiscDegree
import Q484.Local.PlaceProduct
import Q484.PositiveSection.ZeroDiscCost

namespace Q484.PositiveSection
open Q484.Local MvPolynomial NumberField
set_option maxHeartbeats 2500000

theorem zeroOtherRenameEnvelope {F T I : Type} [Field F] [NumberField F]
    (W : T → MvPolynomial Unit F) (i : Unit → I) (hi : Function.Injective i)
    (B : ℕ) (hB : 0 < B)
    (hc : ∀ t a, ∃ z : ℤ, (z : F) = (W t).coeff a ∧ z.natAbs ≤ B) :
    jointEnvelope (K := F) (fun z => ∃ t a, (rename i (W t)).coeff a = z)
      (Real.log (B : ℝ)) := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B from hB)
  have h (t : T) (a : I →₀ ℕ) :
      ∃ z : ℤ, (z : F) = (rename i (W t)).coeff a ∧ z.natAbs ≤ B := by
    by_cases hz : (rename i (W t)).coeff a = 0
    · exact ⟨0, by simp [hz], by simp⟩
    obtain ⟨u,rfl,_⟩ := coeff_rename_ne_zero i (W t) a hz
    rw [coeff_rename_mapDomain i hi]
    exact hc t u
  refine ⟨fun _ => 0,fun _ => Real.log (B : ℝ),fun _ => le_rfl,
    fun _ => Real.log_nonneg hb,?_,?_,?_⟩
  · rintro v _ ⟨t,a,rfl⟩
    obtain ⟨z,hz,_⟩ := h t a
    rw [← hz, Real.exp_zero]
    have hna : IsNonarchimedean v := fun x y => map_add_le_max v x y
    exact hna.apply_intCast_le_one (by simp) (map_one v) (fun x => v.val.map_neg x)
  · rintro v _ ⟨t,a,rfl⟩
    obtain ⟨z,hz,hz'⟩ := h t a
    rw [← hz, map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast, Real.exp_log (by positivity)]
    exact Nat.cast_le.mpr hz'
  · intro s
    simp only [coefficientCost, zero_div, Finset.sum_const_zero, zero_add,
      ← Finset.sum_mul, infinite_weight_normalized, one_mul, le_refl]

theorem zeroOtherDiscWeight (ρ F : Type) [Field F] [NumberField F] {n l : ℕ}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (A J : ℕ) :
    ∃ W : ((Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)) →
      (↥(discIndices l (A+J)) × ↥(discIndices n A)) →
        MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F,
    (∀ t r, W t r = rename Sum.inl
      ((discWeight h (X () : MvPolynomial Unit F) r.1.val t.1 r.2.val).coeff t.2)) ∧
    (∀ t r, (W t r).totalDegree ≤ A+J) ∧
    jointEnvelope (K := F) (fun z => ∃ t r a, (W t r).coeff a = z)
      (Real.log ((2*(n:ℝ)+3)^(A+J))) := by
  let T := (Fin l → ℕ) × ((Fin n ⊕ (Fin n × Fin n)) →₀ ℕ)
  let R := ↥(discIndices l (A+J)) × ↥(discIndices n A)
  let P := fun s : T × R =>
    (discWeight h (X () : MvPolynomial Unit F) s.2.1.val s.1.1 s.2.2.val).coeff s.1.2
  let i : Unit → Unit ⊕ (Option (Fin n) × ρ) := Sum.inl
  refine ⟨fun t r => rename i (P (t,r)),fun _ _ => rfl,?_,?_⟩
  · intro t r
    exact (totalDegree_rename_le _ _).trans ((discWeight_degree (F := F) h r.1.val
      t.1 r.2.val t.2).trans ((mem_discIndices _ _ _).mp r.1.property))
  have hc (s : T × R) (c : Unit →₀ ℕ) :
      ∃ z : ℤ, (z : F) = (P s).coeff c ∧ z.natAbs ≤ (2*n+3)^(A+J) := by
    refine ⟨((discWeight h (X () : MvPolynomial Unit ℤ) s.2.1.val s.1.1 s.2.2.val).coeff
      s.1.2).coeff c,?_,(discWeight_natAbs h s.2.1.val s.1.1 s.2.2.val s.1.2 c).trans
      (Nat.pow_le_pow_right (by omega) ((mem_discIndices _ _ _).mp s.2.1.property))⟩
    unfold P
    change (Int.castRingHom F) (((discWeight h (X () : MvPolynomial Unit ℤ)
      s.2.1.val s.1.1 s.2.2.val).coeff s.1.2).coeff c) = _
    rw [← MvPolynomial.coeff_map, ← MvPolynomial.coeff_map, discWeight_map, MvPolynomial.map_X]
  have he := zeroOtherRenameEnvelope P i Sum.inl_injective _ (by positivity : 0 < (2*n+3)^(A+J)) hc
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  obtain ⟨f,a,hf,ha,hv,hw,cc⟩ := he
  refine ⟨f,a,hf,ha,?_,?_,cc⟩
  · rintro v _ ⟨t,r,c,rfl⟩
    exact hv v _ ⟨(t,r),c,rfl⟩
  · rintro v _ ⟨t,r,c,rfl⟩
    exact hw v _ ⟨(t,r),c,rfl⟩

end Q484.PositiveSection
