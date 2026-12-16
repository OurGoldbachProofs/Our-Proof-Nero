import Q484.General.Upper
import Q484.General.Rational
import Q484.General.IntegralAnchor
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
namespace Q484.General
open Q484.Upper Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem rational_node_criterion (k : ℕ) {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℚ)) (chooseAt : ℕ → ℕ → I) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Z z = ((T i).map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (fp : K) (Φ : ((Fin (k+1) → κ) → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (hf : f ≠ 0) (hc : c ≠ 0)
    (read : ∀ z, Φ (fun x => ∏ j, Z z (x j)) = c * aeval z f)
    (u₁ u₂ : ι → ℂ) (hi : LinearIndependent ℂ ![Z u₁, Z u₂])
    (bound : ℕ)
    (hT : ∀ i, (T i).det ≠ 0) (e : κ) (initial : Set ((Fin (k+1) → κ) → ℤ))
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → κ))
    (he : h e ≠ 0) (hinit : ∀ f ∈ initial, ∀ i, (f i).natAbs ≤ 1)
    (hz : ∀ f ∈ initial, integralForm ℂ f (fun x => ∏ j, h (x j)) = 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (K₀ : Type) [Field K₀] [NumberField K₀] :
    ∃ a₀ : ι → ℤ, aeval (fun i => (a₀ i : ℂ)) f ≠ 0 ∧
    let a := fun i => (a₀ i : ℂ)
    ∃ (den : I → ℕ) (L : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < den i) ∧
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = den i • T i x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) initial (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
      [∀ r, Algebra K₀ (E r)] [∀ r, IsScalarTower ℚ K₀ (E r)]
      [∀ r, FiniteDimensional K₀ (E r)] [∀ r, IsGalois K₀ (E r)]
      [∀ r, Fintype (E r ≃ₐ[K₀] E r)],
    let G := fun r => (E r ≃ₐ[K₀] E r)
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) initial d (level b d) (cutoff b) r (j r)

    let N := fun r => (sampledIndex (F r) (P r) (q r))^(k+1)
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → κ) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        (((Fin (k+1) → κ) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → κ) → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r),
        (((L i).map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : G r) (M : Matrix κ κ (ZMod p.val)) (c : ZMod p.val),
          ((L i).map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (E r ≃ₐ[K₀] E r) →* CoordinateAut (Fin (k+1) → κ) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          Nonempty (NodeOrbitData (fun _ => e) (P r) haux hdv (F r) (B r) (h r) σ
            (Q484.Scales.count b r (j r)) (window b r (j r)) z
            ((Q484.Scales.degree b r (j r) : ℝ)^(-exponent)))) →
    let W := fun r => equationSpace ℂ (F r)
    let m := fun r => sampledIndex (F r) (P r) (q r)
    ( ∀ᶠ r in atTop, 2 ≤ finrank ℂ (W r) →
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m r:ℝ)^bound) ∧ (∀ i, ‖d i‖ ≤ (m r:ℝ)^bound) ∧
      Nonempty (TraceData fp (W r) Φ d
        (fun i => aeval (Option.elim i a nodes) f)
        (fun i x => ∏ l, Z (Option.elim i a nodes) (x l)) none ((2:ℝ)^((m r)^4))⁻¹))
      → fp ≠ 0 := by
  obtain ⟨a₀,ha⟩ := integral_anchor f hf
  refine ⟨a₀,ha,?_⟩
  intro a
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,crit⟩ :=
    rational_criterion k θ T chooseAt h Z C D orbit f a fp Φ c ha hc read u₁ u₂ hi
      bound hT e initial hd he hinit hz hprime pool hδ hδ1 hp hb hexp (Module.finrank ℚ K₀ : ℝ)
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,?_⟩
  intro E _ _ _ _ _ _ _ G P choice F N W B _ compl ρ action models V m trace
  have sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)) := by
    filter_upwards [hp,sel] with r hr hs
    exact (hr _ hs.stage).1
  exact crit (G := G) B compl ρ action
    (dense_node_upper (K := K₀) (L := E) sel sub hb exponent B compl ρ models) trace

end Q484.General
