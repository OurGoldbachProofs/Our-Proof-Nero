import Q484.General.DensePrime
import Q484.General.Tests
import Q484.General.Grid
import Q484.General.DenseSelection

namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem dense_criterion_at (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ,
      Z z = (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (fp : K) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (u₁ u₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Z u₁, Z u₂])
    (bound : ℕ)
    (hT : T.det ≠ 0) (e : κ) (initial : Set (κ → ℤ))
    {p k b d : ℕ} (hd : d = Fintype.card κ)
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (P : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(P r), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, let y := window b r (j r); P r ⊆ primeWindowSet y ∧ δ * ((primeWindowSet y).card : ℝ) ≤ ((P r).card : ℝ))
    (sel : ∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial k p b d r (j r) (q r) (P r))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ u : θ → ℤ, (T.map (MvPolynomial.eval u)).det ≠ 0 → ∀ᶠ r in atTop, ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          ((T.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-exponent)) →
    let W := fun r => equationSpace ℂ (F r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ( ∀ᶠ r in atTop, 2 ≤ finrank ℂ (W r) →
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m r:ℝ)^bound) ∧ (∀ i, ‖d i‖ ≤ (m r:ℝ)^bound) ∧
      Nonempty (TraceData fp (W r) Φ d
        (fun i => aeval (Option.elim i a nodes) f)
        (fun i => Z (Option.elim i a nodes)) none ((2:ℝ)^((m r)^4))⁻¹))
      → fp ≠ 0 := by
  intro F V B _ compl ρ action upper W m trace
  have hj := sel.mono fun _ hr => hr.stage
  have hm := eventually_prime_set hb hj hδ P (by
    filter_upwards [hp] with r hr
    exact ⟨fun p h => ⟨(primeWindow_mem (hr.1 h)).1.le,(primeWindow_mem (hr.1 h)).2.1⟩,
      fun p h => (primeWindow_mem (hr.1 h)).2.2,hr.2⟩)
  have hpos : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hle : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have stable : ∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : θ → ℂ,
      (T.map (eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ W r := by
    apply eventual_matrix_invariance T hT atTop W
    intro u hu
    refine dense_prime_stable F (T.map (eval u)) hd hj (sel.mono fun _ hr => hr.rows)
      hb hexp A P (mul_pos hδ hpos) (mul_le_one₀ hδ1 hpos.le hle) ?_
      B compl ρ (action u hu) upper
    filter_upwards [hp,hm,primeWindow_supply hb hj] with r hh hm' hw
    refine ⟨fun p h => (primeWindow_mem (hh.1 h)).2.1,?_,hm'.1⟩
    rw [mul_assoc δ, mul_div_assoc δ]
    exact (mul_le_mul_of_nonneg_left hw.1 hδ.le).trans hh.2
  refine Q484.General.selected_grid T h Z C D orbit f a fp Φ c ha hc read u₁ u₂ hi
    bound _ m W hN ?_ stable (sel.mono fun _ hr => hr.close) trace
  filter_upwards [sel] with r hr
  obtain ⟨_,_,_,hl,hu,_⟩ := hr.sampling
  exact ⟨hl,hu⟩

end Q484.General



