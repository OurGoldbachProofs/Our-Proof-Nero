import Q484.Readout.ArchPowerRows
import Q484.Readout.PeriodTensor
import Q484.Main.ChartPeriods
import Q484.FourierCut.FamilyPower

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart Q484.FourierCut

private theorem archPowerCard {N a b : ℕ} [NeZero N] {eps : ℝ}
    (h : (a : ℝ) ≤ (N : ℝ)^(-eps) * b) :
    a * ⌊(N : ℝ)^eps⌋₊ ≤ b := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp := Real.rpow_pos_of_pos hN eps
  rw [Real.rpow_neg hN.le, inv_mul_eq_div] at h
  have hh := (mul_le_mul_of_nonneg_left (Nat.floor_le hp.le) (Nat.cast_nonneg a)).trans
    ((le_div_iff₀ hp).mp h)
  exact_mod_cast hh

set_option maxHeartbeats 3200000 in
theorem archPower {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ Idx : Type} [Fintype ρ] [Fintype Idx]
    {n : ℕ} {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (P : E.points) (c : E.parameters (Fin n)) (hc : E.goodParameters c)
    (bost : bostPeriods E) (f : A.variety.left ⟶ space Idx K) (i : Idx)
    (hi : f ⁻¹ᵁ U K i ≠ ⊥) (hC : (E.projection.left ≫ f) ⁻¹ᵁ U K i ≤ C.U)
    (hn : 0 < n) :
    ∃ (eps : ℝ) (v : ℕ), 0 < eps ∧ ∀ᶠ N : ℕ in atTop,
      ∀ [NeZero N] {L : Type} [Field L] [Algebra K L] (ψ : L →ₐ[K] ℂ)
        (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L),
        N • Q = restrictPoints E.total (fieldPointArrow K L) P → Function.Injective label →
        ∃ bad : Fin N → Finset (Fin n → ZMod N),
          (∀ t, (bad t).card * ⌊(N : ℝ)^eps⌋₊ ≤ Nat.card (Fin n → ZMod N)) ∧
          ∀ x : FullGrid (Fin n) N, x.2.1 ∉ bad x.1 → (∀ i, x.2.2 i ∉ bad 0) →
            rowHeight C Q label x ψ.toRingHom ≤ (N : ℝ)^v := by
  obtain ⟨exp, basis, comparison, t, onto, hexp, inc, _, _⟩ := chart_periods E c hc bost
  obtain ⟨e, ker⟩ := period_basis_tensor exp basis comparison inc
  obtain ⟨u, hu⟩ := onto (restrictPoints E.total (fieldPointArrow K ℂ) P)
  obtain ⟨eps,v,heps,hh⟩ := family_readout_power hexp onto e t u f i hi C hC hn
  refine ⟨eps,v+1,heps,?_⟩
  filter_upwards [hh, eventually_ge_atTop 2] with N h hN
  intro inst L _ _ ψ Q label hQ hinj
  have h2 : 2 ≤ (N : ℝ) := by exact_mod_cast hN
  have h1 : 1 ≤ (N : ℝ) := by linarith
  have hw : max 2 ((N : ℝ)^v) ≤ (N : ℝ)^(v+1) := by
    rw [pow_succ]
    exact max_le (h2.trans (le_mul_of_one_le_left (Nat.cast_nonneg N) (one_le_pow₀ h1)))
      (le_mul_of_one_le_right (by positivity) h1)
  suffices hs : ∀ a : Fin N, ∃ bad : Finset (Fin n → ZMod N),
      bad.card * ⌊(N : ℝ)^eps⌋₊ ≤ Nat.card (Fin n → ZMod N) ∧
      ∀ y, y ∉ bad → ∀ z, ‖sectionAt C (C.coord z)
        (exp (((a.val : ℂ) / N) • u) +
          periodValue (exp.comp e.toLinearMap.toAddMonoidHom) N y)‖ ≤ (N : ℝ)^v by
    obtain ⟨bad,hcard,hgood⟩ := archPowerRows C e exp onto ker P u hu _ _ hs ψ Q label hQ hinj
    exact ⟨bad,hcard,fun x hx hj => (hgood x hx hj).trans hw⟩
  intro a
  obtain ⟨bad,hcard,hgood⟩ := h a
  refine ⟨bad,?_,fun y hy => (hgood y hy).2⟩
  rw [Nat.card_eq_fintype_card]
  exact archPowerCard hcard

end Q484.Readout
