import Q484.Criterion.BoundedJetRegisters

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main Q484.Upper Q484.Compression Module MvPolynomial Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem towerRegisters {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k D p : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {f : MvPolynomial ι ℚ} {a : ι → ℤ}
    {v : ι → ℂ} (F : ℕ → Set (TensorWord ι k → ℤ)) (c : TensorWord ι k → ℚ)
    (sizes costs targets : ℕ → ℕ)
    (h : ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let N := sizes r ^ k
      0 < finrank ℚ V ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      HasJetBasis τ U f a V (costs r) (sizes r) D ∧
      0 < N ∧ ¬p ∣ sizes r ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord ι k → ZMod N),
        S.index = sizes r ∧
        (∀ [Fintype S], sampledBounds (sample k τ U v) (sizes r) k N S) ∧
        ∀ g : CoordinateAut (TensorWord ι k) N,
          FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (targets r)) :
    ∀ᶠ r in atTop,
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let m := sizes r
      let N := m ^ k
      let bits := costs r
      let b := targets r
      0 < N ∧ ¬p ∣ m ∧ finrank ℚ V + 1 = finrank ℤ (integralSolutions (F r)) ∧
      ∀ [NeZero N], ∃ S : AddSubgroup (TensorWord ι k → ZMod N),
        S.index = m ∧ (∀ [Fintype S], sampledBounds (sample k τ U v) m k N S) ∧
    ∃ w : ℕ, 0 < w ∧ w ≤ Fintype.card (TensorWord ι k) ∧ w = finrank ℚ V ∧
      ∃ A : Matrix (TensorWord ι k) (Fin w) ℤ, ∃ R : Matrix (Fin w) (TensorWord ι k) ℤ,
      (∀ i j, |A i j| ≤ (2:ℤ)^bits) ∧ R * A = 1 ∧
      Function.LeftInverse (ColumnMap N R) (ColumnMap N A) ∧
      (∀ L : ℕ, L ≤ m^D → ∀ i : Option (ι → Fin L), ∃ z : Fin w → ℂ,
        ‖gridJet k τ U f a i - (fun g => ∑ j, (A g j : ℂ) * z j)‖ ≤ ((2:ℝ)^(m^4))⁻¹ ∧
        ∀ j, ‖z j‖ ≤ w * ((w.factorial * (((Fintype.card (TensorWord ι k) * ((2^bits) * (2^bits)) : ℕ) : ℝ) + 1)^w) *
          (Fintype.card (TensorWord ι k) * (((2^bits : ℕ) : ℝ) * (‖gridJet k τ U f a i‖ + ((2:ℝ)^(m^4))⁻¹))))) ∧
      ∀ g : CoordinateAut (TensorWord ι k) N,
        let Y := S.map g.toAddEquiv.toAddMonoidHom
        let col := ColumnMap N A
        let T := (Y ⊓ col.range).comap Y.subtype
        let idx := (Y ⊔ col.range).index
        Y.index = m ∧ FrequencyBudget Y col.range b ∧ b ≤ idx ∧
        m * Nat.card (Y.comap col) = idx * N ^ Fintype.card (Fin w) ∧
        Nat.card (Y ⧸ T) * (idx * N ^ w) = N ^ Fintype.card (TensorWord ι k) ∧
        ∃ E : S ≃ (Y ⧸ T) × (Y.comap col), ∀ x : S,
          ColumnMap N R (g x.val) = ColumnMap N R (cosetRep T (E x).1).val + (E x).2.val := by
  filter_upwards [h] with r hr
  intro V m N bits b
  obtain ⟨hv,hrank,hj,hn,hp,hs⟩ := hr
  refine ⟨hn,hp,hrank,?_⟩
  intro inst
  obtain ⟨S,hi,hbounds,hbudget⟩ := @hs inst
  obtain ⟨w,hw,he,rest⟩ := boundedJetRegisters (F r) (rationalFunctional ℚ c) S hi hv hj hbudget
  have hwle : w ≤ Fintype.card (TensorWord ι k) := by
    rw [he]
    simpa using V.finrank_le
  exact ⟨S,hi,hbounds,w,hw,hwle,he,rest⟩

end Q484.Criterion

