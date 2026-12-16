import Q484.General.Uniform
import Q484.General.Actions
import Q484.General.SectionRank
namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

theorem rational_criterion (k : ℕ) {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℚ)) (chooseAt : ℕ → ℕ → I) (h : κ → ℂ)
    (Z : (ι → ℂ) → κ → ℂ) (C : ℝ) (D : ℕ)
    (orbit : ∀ i z, ∃ u : θ i → ℂ,
      Z z = ((T i).map (MvPolynomial.eval₂Hom (Rat.castHom ℂ) u)).mulVec h ∧
        ‖u‖ ≤ C*(1+‖z‖)^D)
    (f : MvPolynomial ι ℂ) (a : ι → ℂ) (fp : K) (Φ : ((Fin (k+1) → κ) → ℂ) →L[ℂ] ℂ)
    (c : ℂ) (ha : aeval a f ≠ 0) (hc : c ≠ 0)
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
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent) (A : ℝ) :
    ∃ (den : I → ℕ) (L : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < den i) ∧
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = den i • T i x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) initial (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
    ∀ {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)],
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) initial d (level b d) (cutoff b) r (j r)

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
        (fun i x => ∏ l, Z (Option.elim i a nodes) (x l)) none ((2:ℝ)^((m r)^4))⁻¹))
      → fp ≠ 0 := by
  obtain ⟨den,L,hden,hL,hdet,horbit⟩ := finite_tensor_orbit θ (k+1) T hT h Z C D orbit
  have hn : (∏ _ : Fin (k+1), h e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => he
  obtain ⟨j,q,hN,hD,sel,crit⟩ := selected_criterion (fun i => Option (θ i))
    (fun i => tensorMatrix (k+1) (scaledFamily (L i))) chooseAt
    (fun x => ∏ j, h (x j)) (fun z x => ∏ j, Z z (x j)) (max C 1) D horbit
    f a fp Φ c ha hc read u₁ u₂ (tensor_pair k _ _ hi) bound hdet (fun _ => e)
    initial hd hn hinit hz (Nat.succ_pos k) hprime pool hδ hδ1 hp hb hexp A
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,?_⟩
  intro G _ _ P choice F W B _ compl ρ action upper V m trace
  have hj := sel.mono fun _ hr => hr.stage
  have large (n : ℕ) : ∀ᶠ r in atTop, ∀ p ∈ P r, n < p := by
    have hw := along_stages hj (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
    filter_upwards [hw,hp,hj] with r hr hpr hst
    intro l hl
    exact hr.trans_lt (primeWindow_mem ((hpr _ hst).1 hl)).1
  refine crit (G := G) B compl ρ ?_ upper trace
  intro i
  exact tensor_actions k (L i) P large (G := G) (fun r p g v => ρ r p g v)
    (fun r => choice r = i) (action i)

end Q484.General
