import Q484.NodeVary.Stopping
import Q484.NodeVary.StoppingComparison

namespace Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
variable {κ θ : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]

set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

theorem stopping_single (k : ℕ) (T : Matrix κ κ (MvPolynomial θ ℚ))
    (h : κ → ℂ) (hT : T.det ≠ 0) (e : κ)
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → κ))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    {exponent : ℝ} (hb : 0 < b) (hexp : 1 / (b : ℝ) ≤ exponent)    {C : ℝ} (ha : 0 < exponent) (hC : 0 < C) (deg : ℕ)
    {K : Type} [Field K] [NumberField K] :
    ∃ (den : ℕ) (L : Matrix κ κ (MvPolynomial θ ℤ)), 0 < den ∧
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms κ (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms κ (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms κ (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → κ) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → κ) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → κ) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix κ κ (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let N := fun r => (sampledIndex (F r) (P r) (q r))^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ σ : (E r ≃ₐ[K] E r) →* CoordinateAut (Fin (k+1) → κ) (N r),
          (∀ l, ρ r l = reduceRepresentation (hdv l) σ) ∧
          let event := fun g : E r ≃ₐ[K] E r => FrequencyBudget
            ((samplingSubgroup (fun _ => e) (P r) haux hdv (fun l => pulledGraph (hcpl r l) (z l))).map
              (σ g).toAddEquiv.toAddMonoidHom)
            ((integralSolutions (F r)).toAddSubgroup.map (reduceIntegral (N r)))
            ((window b r (j r)) ^ (Q484.Scales.count b r (j r)))
          let m := sampledIndex (F r) (P r) (q r)
          (badSet event).Nonempty → Nonempty (JetInput event (auxU (k+1) m) m deg
            ((m:ℝ) * smoothR m^C) (precision exponent m (degree b r (j r))))) →
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ᶠ n in atTop, StoppedAt T h (k+1) p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) := by
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    stopping k (fun _ : Unit => θ) (fun _ => T) (fun _ _ => ()) h (fun _ => hT)
      e hd he hprime pool hδ hδ1 hp hb hexp (Module.finrank ℚ K : ℝ)
  refine ⟨den (),L (),hden (),hL (),j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P F W B _ hcpl ρ action models
  have sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)) :=
    (hp.and sel).mono fun _ hr => (hr.1 _ hr.2.stage).1
  have upper := stoppingComparison (K := K) (L := E) (P := P) sel sub hb
    (Nat.succ_pos k) ha hC deg B hcpl ρ models
  obtain ⟨_,R,ht,_,hs⟩ := run (G := fun r => E r ≃ₐ[K] E r) B hcpl ρ
    (fun i u => (action u).mono fun _ hr _ => hr) upper
  exact ⟨R,ht,hs⟩

#print axioms stopping_single
end Q484.NodeVary
