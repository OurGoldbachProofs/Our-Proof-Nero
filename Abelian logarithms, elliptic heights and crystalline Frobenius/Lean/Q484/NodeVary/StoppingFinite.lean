import Q484.General.FilteredPrime
import Q484.General.Tests
import Q484.General.Grid
import Q484.General.DenseSelection

namespace Q484.NodeVary
open Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ : Type} [Fintype κ] [DecidableEq κ]


/-- §4.2, forcing the orbit for a finite family on positive density subpools. -/
theorem stopping_finite {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)) (choice : ℕ → I)
    (hT : ∀ i, (T i).det ≠ 0) (F : ℕ → Set (κ → ℤ))
    {b d : ℕ} (hd : d = Fintype.card κ)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    (rows : ∀ᶠ r in atTop, ∀ f ∈ F r, ∀ i, (f i).natAbs ≤ 2^prevBits b r (j r))
    (P : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(P r), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧ δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ((T i).map (MvPolynomial.eval u)).det ≠ 0 → ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          (((T i).map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-exponent)) →
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      ∀ᶠ n in atTop, ∀ z ∈ equationSpace ℂ (F (R n)), ∀ x : θ i → ℂ,
        ((T i).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ equationSpace ℂ (F (R n)) := by
  intro V B _ compl ρ action upper
  let W := fun r => equationSpace ℂ (F r)
  have hm := eventually_prime_set hb hj hδ P (by
    filter_upwards [hp] with r hr
    exact ⟨fun p h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
      fun p h => (primeWindow_mem (hr.1 h)).2.2,hr.2⟩)
  have hpos : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hle : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have frequent : ∃ i, ∃ᶠ r in atTop, choice r = i := by
    by_contra! hn
    have hz : ∀ᶠ r in atTop, ∀ i, choice r ≠ i := eventually_all.mpr hn
    obtain ⟨r,hr⟩ := hz.exists
    exact hr _ rfl
  obtain ⟨i,hi'⟩ := frequent
  have hex (n : ℕ) : ∃ r, n ≤ r ∧ choice r = i := by
    obtain ⟨r,hr,hn⟩ := (hi'.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨r,hn,hr⟩
  choose R hR hcR using hex
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR tendsto_id
  have stable : ∀ᶠ r in Filter.map R atTop, ∀ z ∈ W r, ∀ x : θ i → ℂ,
      ((T i).map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ W r := by
    apply eventual_matrix_invariance (T i) (hT i) _ W
    intro u hu
    refine filtered_prime_stable _ ht F ((T i).map (eval u)) hd hj rows
      hb hexp A P (mul_pos hδ hpos) (mul_le_one₀ hδ1 hpos.le hle) ?_
      B compl ρ (show ∀ᶠ r in Filter.map R atTop, _ from
        eventually_map.mpr ((ht.eventually (action i u hu)).mono fun n hn => hn (hcR n))) upper
    filter_upwards [hp,hm,primeWindow_supply hb hj] with r hh hm' hw
    refine ⟨fun p h => (primeWindow_mem (hh.1 h)).2.1,?_,hm'.1⟩
    rw [mul_assoc δ, mul_div_assoc δ]
    exact (mul_le_mul_of_nonneg_left hw.1 hδ.le).trans hh.2
  exact ⟨i, R, ht, hcR, eventually_map.mp stable⟩

end Q484.NodeVary
