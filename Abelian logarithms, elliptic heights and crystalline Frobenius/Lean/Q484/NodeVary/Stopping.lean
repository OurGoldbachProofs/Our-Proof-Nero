import Q484.NodeVary.StoppingScaled
import Q484.NodeVary.StoppingSymmetry
import Q484.NodeVary.StoppingIndex
import Q484.NodeVary.StoppingScales
import Q484.NodeVary.StoppingFinite
import Q484.General.Actions
namespace Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ ι K : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]
    [Fintype ι] [DecidableEq ι] [Field K]

def StoppedAt (T : Matrix κ κ (MvPolynomial θ ℚ)) (h : κ → ℂ)
    (k p n D m : ℕ) (F : Set ((Fin k → κ) → ℤ)) : Prop :=
  n ≤ m ∧ m ≤ 2*n ∧ ¬ p ∣ m ∧
  Metric.infDist (fun x : Fin k → κ => ∏ i, h (x i))
    (equationSpace ℂ F : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ ∧
  (∀ (K : Type) [Field K], ∀ v ∈ equationSpace K F,
    ∀ x : Fin k → κ, ∀ σ : Equiv.Perm (Fin k), v x = v (x ∘ σ)) ∧
  (∀ v ∈ equationSpace ℂ F, ∀ x : θ → ℂ,
    (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) x))).mulVec v ∈ equationSpace ℂ F) ∧
  ∃ S : AddSubgroup ((Fin k → κ) → ZMod (m^k)), S.index = m ∧
    (∀ [NeZero (m^k)] [Fintype S], sampledBounds (fun x => ∏ i, h (x i)) m k (m^k) S) ∧
    ∀ (γ : CoordinateAut (Fin k → κ) (m^k)) (U : Submodule ℚ ((Fin k → κ) → ℚ)),
      finrank ℚ U < finrank ℚ (equationSpace ℚ F) →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice U).toAddSubgroup.map (reduceIntegral (m^k))).index

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem stopping (k : ℕ) {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix κ κ (MvPolynomial (θ i) ℚ)) (chooseAt : ℕ → ℕ → I) (h : κ → ℂ)
    (hT : ∀ i, (T i).det ≠ 0) (e : κ)
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → κ))
    (he : h e ≠ 0)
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
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms κ (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms κ (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)],
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms κ (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → κ) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        (((Fin (k+1) → κ) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → κ) → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r),
        (((L i).map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : G r) (M : Matrix κ κ (ZMod p.val)) (c : ZMod p.val),
          ((L i).map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (hcpl r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-exponent)) →
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      ∀ᶠ n in atTop, StoppedAt (T i) h (k+1) p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) := by
  choose den L hden hL hdet hten using fun i => stopping_tensor_family (k+1) (T i) (hT i)
  have hn : (∏ _ : Fin (k+1), h e) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => he
  obtain ⟨j,q,hN,hD,sel⟩ := dense_selected_sequence (fun _ : Fin (k+1) => e)
    (fun x => ∏ i, h (x i)) hn (symmetryForms κ (k+1)) (fun _ hf => symmetric_form_bound hf)
    (tensor_symmetry_zero (k+1) h) (Nat.succ_pos k) hprime hd hb hδ pool hp
  have hj := sel.mono fun _ hr => hr.stage
  have hpool := (hp.and hj).mono fun _ hr => hr.1 _ hr.2
  obtain ⟨scale,small,good⟩ := stoppingScales (P := fun r => pool r (j r)) hb hδ hpool sel
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro G _ _ P choice F W B _ compl ρ action upper
  have large (n : ℕ) : ∀ᶠ r in atTop, ∀ p ∈ P r, n < p := by
    have hw := along_stages hj (P := fun r i => n ≤ window b r i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop n))
    filter_upwards [hw,hp,hj] with r hr hpr hst
    intro l hl
    exact hr.trans_lt (primeWindow_mem ((hpr _ hst).1 hl)).1
  obtain ⟨i,R,ht,hc,stable⟩ := stopping_finite (fun i => Option (θ i))
    (fun i => tensorMatrix (k+1) (scaledFamily (L i))) choice
    (fun i => stopping_scaled_tensor_det (k+1) (hdet i)) F hd hj
    (sel.mono fun _ hr => hr.rows) P hδ hδ1 hpool hb hexp A (G := G) B compl ρ
    (fun i => tensor_actions k (L i) P large (G := G) (fun r p g v => ρ r p g v)
      (fun r => choice r = i) (action i)) upper
  refine ⟨i,R,ht,hc,?_⟩
  filter_upwards [stable,ht.eventually good,ht.eventually sel] with n hs hg hr
  exact ⟨hg.2.1,hg.2.2.1,hg.2.2.2,hr.close,
    fun K _ _ hv => stage_tensor_symmetric K (k+1) h d (level b d) (cutoff b) (R n) (j (R n)) hv,
    stopping_scaled_tensor_invariance (k+1) (hden i) (hL i) _ hs,
    conditioned_smaller_index hr.sampling (B (R n)) (compl (R n)) _ hg.1⟩

#print axioms stopping
end Q484.NodeVary

