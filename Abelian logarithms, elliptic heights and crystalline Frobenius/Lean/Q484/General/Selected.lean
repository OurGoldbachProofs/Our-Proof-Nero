import Q484.General.FiniteCriterion
namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem selected_criterion {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)) (chooseAt : ℕ → ℕ → I) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Z z = ((T i).map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (fp : K) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (Z z) = c * aeval z f)
    (u₁ u₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Z u₁, Z u₂])
    (bound : ℕ)
    (hT : ∀ i, (T i).det ≠ 0) (e : κ) (initial : Set (κ → ℤ))
    {p k b d : ℕ} (hd : d = Fintype.card κ)
    (he : h e ≠ 0) (hinit : ∀ f ∈ initial, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ initial, integralForm ℂ f h = 0)
    (hk : 0 < k) (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ) :
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt e h initial k p b d r (j r) (q r) (pool r (j r))) ∧
    ∀ {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)],
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)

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
    let W := fun r => equationSpace ℂ (F r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ( ∀ᶠ r in atTop, 2 ≤ finrank ℂ (W r) →
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m r:ℝ)^bound) ∧ (∀ i, ‖d i‖ ≤ (m r:ℝ)^bound) ∧
      Nonempty (TraceData fp (W r) Φ d
        (fun i => aeval (Option.elim i a nodes) f)
        (fun i => Z (Option.elim i a nodes)) none ((2:ℝ)^((m r)^4))⁻¹))
      → fp ≠ 0 := by
  obtain ⟨j,q,hN,hD,sel⟩ := dense_selected_sequence e h he initial hinit hz hk hprime hd hb hδ pool hp
  refine ⟨j,q,hN,hD,sel,?_⟩
  intro G _ _
  exact finite_criterion_at θ T (fun r => chooseAt r (j r)) h Z C D orbit f a fp Φ c ha hc read
    u₁ u₂ hi bound hT e initial hd hN (fun r => pool r (j r)) hδ hδ1
    (by filter_upwards [sel,hp] with r hr hpr; exact hpr _ hr.stage)
    sel hb hexp A (G := G)

end Q484.General
