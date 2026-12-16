import Q484.Local.DiscLetterCoefficient
import Q484.Local.DiscReceivingRate

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Q484.Division
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth MvPolynomial

variable {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [NormedField L] [Algebra K F] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)

include hs in
set_option maxHeartbeats 2500000 in
theorem discReceivingBudget {U : Type} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (bitsMax d : ℕ) (δ H : ℝ) (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hH : 1 ≤ H)
    (hx : ∀ (v : ↥(receivingPlaces F place)) x, accept v x →
      ‖σ ((receivingIndex F place).symm v) ((x.1.val : F) / N)‖ ≤ 1)
    (hb : ∀ (v : ↥(receivingPlaces F place)) x, accept v x →
      ∀ (keep : chartKeep C 0 label x) (r : Option (Fin n)) (t : ρ) (m : Fin n → ℕ),
      ‖σ ((receivingIndex F place).symm v)
        (sectionJet C Δ (gridBlock 0 label x r) (keep r) (C.coord t) m)‖ * δ ^ (∑ u, m u) ≤ H)
    (hq : ∀ v u m, ‖σ v ((q u).coeff m)‖ ≤ (2:ℝ)^bitsMax)
    (hdeg : ∀ u, (q u).totalDegree ≤ d) :
    let Brecv := (bitsMax:ℝ)*Real.log 2 + (d:ℝ)*Real.log H + ((A+J:ℕ):ℝ)*Real.log (1/δ)
    ∃ rate : FinitePlace F → ℝ, (∀ w, 0 ≤ rate w) ∧
      (∀ s : Finset (FinitePlace F), (∑ w ∈ s, rate w / Module.finrank ℚ F) ≤ Brecv) ∧
      ∀ (v : ↥(receivingPlaces F place)) x, accept v x →
        ∀ u, ∀ j ∈ jetIndices l J, ∀ b,
        v.val ((discLetter h C label i e Δ (q u) A J x j).coeff b) ≤ Real.exp (rate v.val) := by
  intro Brecv
  have hδ : 1 ≤ 1 / δ := (one_le_div hd).mpr hd1
  have hB : 0 ≤ Brecv :=
    add_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hH)))
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hδ))
  refine discReceivingRate p place σ hs h C label i e Δ q A J accept Brecv hB ?_
  intro v x hv u j _ b
  let t := (receivingIndex F place).symm v
  have hl := discLetterCoefficient h C label i e Δ (q u) A J x (σ t).toRingHom ultra
    hd hd1 hH (hx v x hv) (hb v x hv) (hq t u) j b
  refine hl.trans ?_
  have hHp : 0 < H := zero_lt_one.trans_le hH
  unfold Brecv
  rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ)<2), Real.exp_log hHp, Real.exp_log (by positivity : 0 < 1 / δ),
    one_div, inv_pow, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (hdeg u)) (by positivity)) (by positivity)

end Q484.Local
