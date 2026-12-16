import Q484.General.Family
import Q484.General.Grid
import Q484.General.Selection

namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem criterion_at (T : Matrix κ κ (MvPolynomial θ ℤ)) (h : κ → ℂ)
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
    (sel : ∀ᶠ r in atTop, Q484.General.SelectedAt e h initial k p b d r (j r) (q r))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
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
  intro F P V B _ compl ρ action upper W m trace
  have stable := family_stable F T hT hd (j := j) (sel.mono fun _ hr => hr.stage)
    (sel.mono fun _ hr => hr.rows) hb hexp A B compl ρ action upper
  refine Q484.General.selected_grid T h Z C D orbit f a fp Φ c ha hc read u₁ u₂ hi
    bound _ m W hN ?_ stable (sel.mono fun _ hr => hr.close) trace
  filter_upwards [sel] with r hr
  obtain ⟨_,_,_,hl,hu,_⟩ := hr.sampling
  exact ⟨hl,hu⟩

end Q484.General

