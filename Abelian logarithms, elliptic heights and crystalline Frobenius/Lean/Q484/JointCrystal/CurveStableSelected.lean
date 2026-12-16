import Q484.General.DenseSelection
import Q484.Upper.NodeData

import Q484.General.Upper
import Q484.General.DenseCriterion
import Q484.JointCrystal.CurveStableDense

namespace Q484.JointCrystal
open Q484.General
open Q484.Main Q484.Scales Q484.Stopping Q484.Upper Filter Finset
open scoped Classical

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

/-- Only stages satisfying the sampling constraints require a global lift.
The lift may depend on the graph tested at that stage. -/
theorem curve_stable_selected {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {initial : Set (κ → ℤ)} {k p b d : ℕ}
    {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e x initial k p b d r (j r) (q r) (P r))
    (M L₀ : ℕ) (hd : d = Fintype.card κ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧
      δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (hb : 0 < b) (a : ℝ) (ha : 1 / (b : ℝ) ≤ a)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ r, Field (L r)] [∀ r, NumberField (L r)]
    [∀ r, Algebra K (L r)] [∀ r, IsScalarTower ℚ K (L r)]
    [∀ r, FiniteDimensional K (L r)] [∀ r, IsGalois K (L r)]
    [∀ r, Fintype (L r ≃ₐ[K] L r)] :
    let F := fun r => Q484.General.stageSystem x initial d (level b d) (cutoff b) r (j r)
    let N := fun r => (sampledIndex (F r) (P r) (q r))^k
    let W := fun r (l : ↥(P r)) => reducedEquationLattice l.val (F r)
    ∀ (B : ∀ r, ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ l : ↥(P r), IsCompl (W r l) (B r l))
      (ρ : ∀ r, ∀ l : ↥(P r), (L r ≃ₐ[K] L r) →*
        ((κ → ZMod l.val) ≃ₗ[ZMod l.val] (κ → ZMod l.val))),
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (L r ≃ₐ[K] L r) →* CoordinateAut κ (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (NodeOrbitData e (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((degree b r (j r) : ℝ)^(-a)))) →
      ∀ᶠ r in atTop, ∃ U ⊆ P r, M + L₀ * prevBits b r (j r) < U.card ∧
        ∀ p : ↥(P r), p.val ∈ U → ∀ g : L r ≃ₐ[K] L r,
        ∀ y ∈ equationSpace (ZMod p.val) (F r),
          ρ r p g y ∈ equationSpace (ZMod p.val) (F r) := by
  intro F N W B _ h ρ models
  have upper := dense_node_upper (K := K) (L := L) sel
    (hp.mono fun _ h => h.1) hb a B h ρ models
  have hj := sel.mono fun _ hr => hr.stage
  have hm := eventually_prime_set hb hj hδ P (by
    filter_upwards [hp] with r hr
    exact ⟨fun p h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
      fun p h => (primeWindow_mem (hr.1 h)).2.2,hr.2⟩)
  have hpos : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hle : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  refine curve_stable_dense F (fun r => M + L₀ * prevBits b r (j r)) hd hj
    (sel.mono fun _ hr => hr.rows) hb ha (Module.finrank ℚ K : ℝ) P
    (mul_pos hδ hpos) (mul_le_one₀ hδ1 hpos.le hle) ?_ ?_ B h ρ upper
  · filter_upwards [hp,hm,primeWindow_supply hb hj] with r hh hm' hw
    refine ⟨fun p h => (primeWindow_mem (hh.1 h)).2.1,?_,hm'.1⟩
    rw [mul_assoc δ, mul_div_assoc δ]
    exact (mul_le_mul_of_nonneg_left hw.1 hδ.le).trans hh.2
  · filter_upwards [hm, eventually_ge_atTop (d*d+M+d+L₀+1)] with r hr hlarge
    have hr1 : 1 ≤ r := by omega
    have hcount : r ≤ Q484.Scales.count b r (j r) := by
      simpa [Q484.Scales.count] using Nat.pow_le_pow_right hr1
        (show 1 ≤ step b (j r) from step_pos hb _)
    have hmul : prevBits b r (j r) * (d + L₀) ≤ Q484.Scales.count b r (j r) :=
      (Nat.mul_le_mul_left _ (show d + L₀ ≤ r by omega)).trans (Nat.div_mul_le_self _ _)
    have hc := hr.1
    rw [Nat.mul_add, Nat.mul_comm _ L₀] at hmul
    rw [Nat.add_mul]
    omega

end Q484.JointCrystal
