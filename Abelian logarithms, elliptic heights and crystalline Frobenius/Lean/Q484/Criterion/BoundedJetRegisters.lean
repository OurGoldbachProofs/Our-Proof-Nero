import Q484.Criterion.GramCoordinates
import Q484.Criterion.JetRegisters
import Q484.Main.FourTests

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main Q484.Upper Q484.Compression Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem boundedJetRegisters {ι : Type} [Fintype ι] [DecidableEq ι] {k N m bits D b : ℕ} [NeZero N]
    {τ : ℂ} {U : Matrix ι ι ℂ} {f : MvPolynomial ι ℚ} {a : ι → ℤ}
    (F : Set (TensorWord ι k → ℤ)) (φ : (TensorWord ι k → ℚ) →ₗ[ℚ] ℚ)
    (S : AddSubgroup (TensorWord ι k → ZMod N)) (hi : S.index = m) :
    let V := equationSpace ℚ F ⊓ LinearMap.ker φ
    0 < finrank ℚ V → HasJetBasis τ U f a V bits m D →
    (∀ g : CoordinateAut (TensorWord ι k) N, FrequencyBudget (S.map g.toAddEquiv.toAddMonoidHom)
      ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) b) →
    ∃ w : ℕ, 0 < w ∧ w = finrank ℚ V ∧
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
  intro V hv hj hb
  obtain ⟨w,hw,he,A,R,ha,hr,hl,hgrid,hcos⟩ := jetRegisters F φ S hi hv hj hb
  refine ⟨w,hw,he,A,R,ha,hr,hl,?_,hcos⟩
  intro L hL i
  obtain ⟨z,hz⟩ := hgrid L hL i
  exact ⟨z,hz,gram_coordinates A R hr (2^bits) (by simpa using ha) z _ _ hz⟩

end Q484.Criterion
