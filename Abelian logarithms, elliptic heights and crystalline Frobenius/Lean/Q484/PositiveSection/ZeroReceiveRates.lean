import Q484.PositiveSection.ZeroQEnvelope
import Q484.Local.DiscRowControl
import Q484.Local.DiscReceivingBudget
import Q484.Local.ReceiveRatio

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.PositiveSection
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial
open Q484.Local Q484.Main Q484.TangentBase

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

theorem zeroReceiveRates {K F L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (τ : F →ₐ[K] ℂ)
    {U : Type} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (bits : U → ℕ) (bitsMax d e₀ : ℕ) (δ H : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H) (hheight : (p:ℝ)^e₀ ≤ H)
    (hn : ¬p ∣ N) {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    (ctrl : jetControl E params good ep C H δ) (hΔ : SectionDirectionsL (E := E) C params good Δ)
    (root : F) (hr : root ^ 2 = -1) (hb : ∀ u, bits u ≤ bitsMax)
    (hden : ∀ u m, ∃ a c : ℤ, (2:F)^(bits u) * (q u).coeff m = (a:F) + (c:F) * root)
    (hdeg : ∀ u, (q u).totalDegree ≤ d) :
    let Brecv := (bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log H + ((A+J:ℕ):ℝ)*Real.log (1/δ)
    let rate := receivingCost (F := F) p Brecv
    (∀ w, 0 ≤ rate w) ∧
    (∀ s : Finset (FinitePlace F), (∑ w ∈ s, rate w / Module.finrank ℚ F) ≤ Brecv) ∧
    ∀ accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop,
      (∀ w x, accept w x → ∀ (hx : chartKeep C 0 label x) j t,
        ‖algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
          (sectionValue C.U (C.coord t) (gridBlock 0 label x j).toMul.left (hx j))‖ ≤ (p : ℝ)^e₀) →
      ∀ (v : ↥(receivingPlaces F place)) x, accept v x → ∀ u, ∀ j ∈ jetIndices l J, ∀ b,
        v.val ((discLetter h C label i e Δ (q u) A J x j).coeff b) ≤ Real.exp (rate v.val) := by
  intro Brecv rate
  have hB : 0 ≤ Brecv :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hH)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hd).mpr hd1)))
  refine ⟨receivingCost_nonneg p hB, receivingCost_sum p hB, ?_⟩
  intro accept hacc v x hv u j _ b
  let t := (receivingIndex F place).symm v
  have hx : ‖σ t ((x.1.val : F) / N)‖ ≤ 1 := by
    rw [hs]
    exact receiveRatio F p place t _ _ hn
  have hrow (keep : chartKeep C 0 label x) (r : Option (Fin n)) (a : ρ) (m : Fin n → ℕ) :
      ‖σ t (sectionJet C Δ (gridBlock 0 label x r) (keep r) (C.coord a) m)‖ *
        δ ^ (∑ z, m z) ≤ H := by
    have hval (k : ρ) : ‖σ t (sectionValue C.U (C.coord k)
        (gridBlock 0 label x r).toMul.left (keep r))‖ ≤ H := by
      rw [hs]
      exact (hacc v x hv keep r k).trans hheight
    exact ((ctrl Δ hΔ τ _ (keep r) (σ t) hval).choose_spec a).1 m
  have hq := zeroQReceiving p place σ hs q bits bitsMax root hr hb hden
  apply receivingCost_exp p place σ hs v _ Brecv
  refine (discLetterCoefficient h C label i e Δ (q u) A J x (σ t).toRingHom ultra
    hd hd1 hH hx hrow (hq t u) j b).trans ?_
  have hHp : 0 < H := zero_lt_one.trans_le hH
  unfold Brecv
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log hHp, Real.exp_log (by positivity : 0 < 1 / δ),
    one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (hdeg u)) (by positivity)) (by positivity)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.zeroReceiveRates
