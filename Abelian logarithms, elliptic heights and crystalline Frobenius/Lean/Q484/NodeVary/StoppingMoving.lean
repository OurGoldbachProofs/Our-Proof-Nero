import Q484.NodeVary.Stopping
import Q484.NodeVary.StoppingPointwise
import Q484.NodeVary.StoppingComplex
import Q484.NodeVary.StoppingEuclidean
import Q484.NodeVary.StoppingPrecision
import Q484.NodeVary.StoppingSatisfies

namespace Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem stopping_moving (k : ℕ) {d₀ : ℕ} {I : Type} [Fintype I] (θ : I → Type) [∀ i, Fintype (θ i)] [∀ i, DecidableEq (θ i)]
    (T : ∀ i, Matrix (Fin d₀) (Fin d₀) (MvPolynomial (θ i) ℚ)) (chooseAt : ℕ → ℕ → I) (h : (Fin d₀) → ℂ)
    (hT : ∀ i, (T i).det ≠ 0) (e : (Fin d₀))
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1)) (A : ℝ) :
    ∃ (den : I → ℕ) (L : ∀ i, Matrix (Fin d₀) (Fin d₀) (MvPolynomial (θ i) ℤ)),
      (∀ i, 0 < den i) ∧
      (∀ i x y, MvPolynomial.map (Int.castRingHom ℚ) (L i x y) = den i • T i x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)],
    let P := fun r => pool r (j r)
    let choice := fun r => chooseAt r (j r)
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ i, ∀ u : θ i → ℤ, ∀ᶠ r in atTop, choice r = i → ∀ p : ↥(P r),
        (((L i).map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : G r) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          ((L i).map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : G r → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ((univ.filter (fun γ : G r => γ ≠ 1 ∧ moving (m := m r) S g h
            (degree b r (j r) : ℝ) (1/2) γ)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-exponent d₀ (k+1)) * (A * (Fintype.card (G r) : ℝ))) →
    ∃ (i : I) (R : ℕ → ℕ), Tendsto R atTop atTop ∧ (∀ n, choice (R n) = i) ∧
      ∀ᶠ n in atTop, StoppedAt (T i) h (k+1) p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) ∧
        Metric.infDist (WithLp.toLp 2 (fun x : Fin (k+1) → Fin d₀ => ∏ i, h (x i)) :
          EuclideanSpace ℂ (Fin (k+1) → Fin d₀))
          (complexSpace (equationSpace ℚ (F (R n))) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d (R n)) (j (R n)))^5))⁻¹ := by
  have hd₀ : 0 < d₀ := Nat.zero_lt_of_lt e.isLt
  have hb : 0 < b := hbdef.symm ▸ stopping_b_pos hd₀ (Nat.succ_pos k)
  have hexp : 1 / (b : ℝ) ≤ exponent d₀ (k+1) := by
    rw [hbdef, stopping_exponent]
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    stopping k θ T chooseAt h hT e hd he hprime pool hδ hδ1 hp hb hexp A
  refine ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,?_⟩
  intro G _ _ P choice F W B _ hcpl ρ action models
  have sub : ∀ᶠ r in atTop, P r ⊆ primeWindowSet (window b r (j r)) :=
    (hp.and sel).mono fun _ hr => (hr.1 _ hr.2.stage).1
  have close : ∀ᶠ r in atTop,
      Metric.infDist (WithLp.toLp 2 (fun x : Fin (k+1) → Fin d₀ => ∏ i, h (x i)) :
        EuclideanSpace ℂ (Fin (k+1) → Fin d₀))
        (complexSpace (equationSpace ℚ (F r)) : Set _) ≤
        ((2:ℝ)^((stageSize d (level b d r) (j r))^5))⁻¹ := by
    filter_upwards [sel,stoppingEuclidean (fun x => ∏ i, h (x i))
      (symmetryForms (Fin d₀) (k+1)) (fun _ hf => symmetric_form_bound hf)
      (tensor_symmetry_zero (k+1) h) hd hb] with r hr hv
    obtain ⟨v,hv,he'⟩ := hv _ hr.stage
    exact (Metric.infDist_le_dist_of_mem (mem_complexSpace_equationSpace (F r) hv)).trans
      (by rwa [dist_eq_norm])
  have prec := stopping_precision scale (n := fun r => stageSize d (level b d r) (j r))
    (sel.mono fun _ hr => hr.sampling.2.2.2.2.1) hN d₀ (k+1)
  have hd' : d = d₀^(k+1) := by simpa using hd
  have sat := stoppingSatisfies hd' (Nat.succ_pos k) hb sel
  have upper := stoppingPointwise (G := G) (P := P) sel sub hb (exponent d₀ (k+1)) A B hcpl ρ (by
    filter_upwards [models,close,prec,sat] with r hm hc ht hs
    intro inst haux hdv z
    obtain ⟨g,hg,count⟩ := hm haux hdv z
    refine ⟨fun γ => Q484.Tensor.tensorRelabel (k+1) (g γ),hg,lt_of_le_of_lt ?_ count⟩
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    · intro γ hγ
      obtain ⟨hγ',hi⟩ := (Finset.mem_filter.mp hγ).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hγ',equationSpace ℚ (F r),
        hs _ hi,hc.trans ht⟩)
  obtain ⟨i,R,ht,hc,hs⟩ := run (G := G) B hcpl ρ action upper
  exact ⟨i,R,ht,hc,hs.and (ht.eventually close)⟩

#print axioms stopping_moving
end Q484.NodeVary

