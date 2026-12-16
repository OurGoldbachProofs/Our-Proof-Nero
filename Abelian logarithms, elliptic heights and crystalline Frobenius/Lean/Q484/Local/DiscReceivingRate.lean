import Q484.Local.DiscLetter
import Q484.Local.PlaceIndex
import Q484.Local.ReceivingCost
import Q484.Smooth.JetLayers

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
theorem receivingCost_exp (v : ↥(receivingPlaces F place)) (a : F) (B : ℝ)
    (ha : ‖σ ((receivingIndex F place).symm v) a‖ ≤ Real.exp B) :
    v.val a ≤ Real.exp (receivingCost p B v.val) := by
  let t := (receivingIndex F place).symm v
  have hd : (Module.finrank ℚ F : ℝ) ≠ 0 := by
    exact_mod_cast (show 0 < Module.finrank ℚ F from Module.finrank_pos).ne'
  rw [hs] at ha
  have hc := (receive_scale_le F p place t a (Real.exp B) (Real.exp_pos _).le).mpr ha
  rw [← receivingIndex_val F place v]
  refine hc.trans_eq ?_
  rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  apply congrArg Real.exp
  unfold ballWeight receivingCost
  rw [div_right_comm, div_mul_cancel₀ _ hd, mul_comm]

include hs in
set_option maxHeartbeats 2500000 in
theorem discReceivingRate {U : Type} {V : AbelianVariety K} {E : VectorExtension V}
    {ρ : Type} [Fintype ρ] {n N l : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    (Δ : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F) (A J : ℕ)
    (accept : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (Brecv : ℝ) (hb : 0 ≤ Brecv)
    (bound : ∀ (v : ↥(receivingPlaces F place)) x, accept v x →
      ∀ u, ∀ j ∈ jetIndices l J, ∀ b, ‖σ ((receivingIndex F place).symm v)
        ((discLetter h C label i e Δ (q u) A J x j).coeff b)‖ ≤ Real.exp Brecv) :
    ∃ rate : FinitePlace F → ℝ, (∀ w, 0 ≤ rate w) ∧
      (∀ s : Finset (FinitePlace F), (∑ w ∈ s, rate w / Module.finrank ℚ F) ≤ Brecv) ∧
      ∀ (v : ↥(receivingPlaces F place)) x, accept v x →
        ∀ u, ∀ j ∈ jetIndices l J, ∀ b,
        v.val ((discLetter h C label i e Δ (q u) A J x j).coeff b) ≤ Real.exp (rate v.val) := by
  refine ⟨receivingCost p Brecv, receivingCost_nonneg p hb, receivingCost_sum p hb, ?_⟩
  intro v x hx u j hj b
  exact receivingCost_exp p place σ hs v _ Brecv (bound v x hx u j hj b)

end Q484.Local

