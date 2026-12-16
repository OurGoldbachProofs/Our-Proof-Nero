import Q484.Signed.CMMarkChiAxis
import Q484.Signed.CMMarkScalarJet

namespace Q484.Signed
open Q484.HeightGrid Q484.Crystal MvPolynomial NumberField
open scoped Classical

variable {I J F K : Type} [Field F] [NumberField F] [NormedField K]
    {base N factor cut d : ℕ} {B δ : ℝ}

private theorem cm_root_term (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (ρ : F) (hN : 0 < N) (hρ : ρ^N = 1) :
    MatrixExpansion c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut 0 0 1
      (Matrix.of fun _ _ : Unit => σ ρ) ∧ ‖σ ρ‖ ≤ 1 := by
  have hi : IsIntegral ℤ ρ := by
    apply IsIntegral.of_pow (n := N) hN
    rw [hρ]
    exact isIntegral_one
  have hn : ‖σ ρ‖ ≤ 1 := by
    by_contra! h
    have he := pow_lt_pow_left₀ h zero_le_one hN.ne'
    rw [one_pow,← norm_pow,← map_pow,hρ,map_one,norm_one] at he
    exact lt_irrefl _ he
  refine ⟨?_,hn⟩
  have hc : clearsGrid (base^0*N^0) (C ρ : MvPolynomial (MarkParam I J) F) := by
    let r : 𝓞 F := ⟨ρ,hi⟩
    have er : algebraMap (𝓞 F) F r = ρ := rfl
    refine ⟨C r,?_⟩
    rw [pow_zero,pow_zero,one_mul,Nat.cast_one,map_one,one_mul,map_C,er]
  have h := cm_mark_jet_term (base := base) (N := N) (factor := factor) (cut := cut)
    (u := 0) (v := 0) (d := 0) (A := 1) c ((eval x).comp (MvPolynomial.map σ)) R ξ
    (C ρ) (by simp) le_rfl le_rfl hc (by simpa using hn)
  simpa using h

variable (p : ℕ) [Fact p.Prime] [CharZero K] [NormedAlgebra ℚ_[p] K]

theorem cm_mark_exp_axis (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (hB : 1 ≤ B) (hδ : 0 ≤ δ) (z : K) (hz : z = 1 ∨ z = -1) :
    CMUnitJet c φ R base N factor cut (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) δ
      (cmJetMatrix S (cmMarkChiAxis axis z)) (cmJetMatrix S (cmMarkChiAxis axis z)) := by
  have hb0 := zero_le_one.trans hB
  have hn : ‖z‖ ≤ B := by rcases hz with h|h <;> simpa [h] using hB
  have hex : ∃ q : MvPolynomial (MarkParam I J) F, q.totalDegree ≤ 1 ∧ clearsGrid 1 q ∧ φ q = z := by
    rcases hz with e|e
    · exact ⟨1, by simp, ⟨1, by simp⟩, (map_one φ).trans e.symm⟩
    · refine ⟨-1, ?_, ⟨-1, ?_⟩, ?_⟩
      · rw [totalDegree_neg,totalDegree_one]; exact Nat.zero_le _
      · rw [Nat.cast_one,map_one,one_mul,map_neg,map_one]
      · rw [map_neg,map_one,e]
  obtain ⟨q,hq,hc,eq⟩ := hex
  refine ⟨?_,cm_mark_chi_axis_error p axis S hS z hn hδ⟩
  apply cm_mark_weighted_jet S hS _ zero_le_one (by positivity)
  intro t _
  simp only [cmMarkChiAxis,one_mul,zero_add]
  by_cases ht : t = Pi.single axis (t axis)
  · rw [ite_eq_left ht,cm_chi_sum axis t ht]

    have h := cm_chi_power (base := base) (N := N) (factor := factor) (cut := cut)
      (A := (B * (p : ℝ))^(t axis)) c φ R ξ q hq hc (t axis)
      (by rw [eq]; exact cm_chi_norm p z hn _)
    simpa only [eq] using h
  rw [ite_eq_right ht]
  exact cm_mark_zero_entry (by positivity)

theorem cm_mark_root_axis_signed [CompleteSpace K] [IsUltrametricDist K]
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (ρ : F) (hN : 0 < N) (hρ : ρ^N = 1) (hR : ∀ i, 0 ≤ R i) (hB : 1 ≤ B) (hδ : 0 ≤ δ) (z : K) (hz : z = 1 ∨ z = -1) :
    CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) δ
      (σ ρ • cmJetMatrix S (cmMarkChiAxis axis z)) (σ ρ • cmJetMatrix S (cmMarkChiAxis axis z)) := by
  obtain ⟨hc,hn⟩ := cm_root_term (base := base) (factor := factor) (cut := cut)
    c σ x R ξ ρ hN hρ
  have hb0 := zero_le_one.trans hB
  have hb : 0 ≤ B * (p : ℝ) := by positivity
  have hs := cm_mark_scalar_jet (fun r : ↥S => ∑ i, r.val i) hc hn hn
    (show ‖σ ρ - σ ρ‖ ≤ δ by rwa [sub_self,norm_zero]) hb
  have h := (CMUnitJet.of_zero_one hs.1 hs.2).mul
    (cm_mark_exp_axis p c _ R ξ axis S hS hB hδ z hz) hR hb hδ
  simpa only [Matrix.smul_mul,Matrix.one_mul] using h

theorem cm_mark_root_axis [CompleteSpace K] [IsUltrametricDist K]
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (R : MarkParam I J → ℝ) (ξ : MarkIndex I J) (axis : Fin d)
    (S : Finset (Fin d → ℕ)) (hS : ∀ i ∈ S, ∀ t, t ≤ i → t ∈ S)
    (ρ : F) (hN : 0 < N) (hρ : ρ^N = 1) (hR : ∀ i, 0 ≤ R i) (hB : 1 ≤ B) (hδ : 0 ≤ δ) :
    CMUnitJet c ((eval x).comp (MvPolynomial.map σ)) R base N factor cut
      (fun r : ↥S => ∑ i, r.val i) (B * (p : ℝ)) δ
      (σ ρ • cmJetMatrix S (cmMarkChiAxis axis 1)) (σ ρ • cmJetMatrix S (cmMarkChiAxis axis 1)) :=
  cm_mark_root_axis_signed p c σ x R ξ axis S hS ρ hN hρ hR hB hδ 1 (Or.inl rfl)

end Q484.Signed
