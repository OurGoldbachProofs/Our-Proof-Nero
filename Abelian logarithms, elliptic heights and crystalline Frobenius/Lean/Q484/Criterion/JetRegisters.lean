import Q484.Criterion.OrbitRegisters
import Q484.Main.FourTests

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main Q484.Upper Q484.Compression Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem jetRegisters {ι : Type} [Fintype ι] [DecidableEq ι] {k N m bits D b : ℕ} [NeZero N]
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
        ‖gridJet k τ U f a i - (fun g => ∑ j, (A g j : ℂ) * z j)‖ ≤ ((2:ℝ)^(m^4))⁻¹) ∧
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
  intro V hv hj hbudget
  obtain ⟨w,B,hB,hgrid⟩ := hj
  obtain ⟨u,_,_,he⟩ := section_equations φ
  have hw : w = finrank ℚ V := by
    have h := rational_equation_rank (insert u F)
    rw [(he F).1,(he F).2,Module.finrank_eq_card_basis B,Fintype.card_fin] at h
    exact h.symm
  obtain ⟨A,R,hA,hR,hleft,hall⟩ := orbitRegisters (N := N) V B
  refine ⟨w,hw.symm ▸ hv,hw,A,R,fun i j => ?_,hR,hleft,?_,
    fun g => hall S g.toAddEquiv m b hi (hbudget g)⟩
  · rw [hA]
    exact hB j i
  · intro L hL i
    obtain ⟨z,hz,hnear⟩ := hgrid L hL i
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
    refine ⟨c,?_⟩
    have eq : (fun g => ∑ j, (A g j : ℂ) * c j) = z := by
      rw [← hc]
      funext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,hA]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    exact hnear

end Q484.Criterion
