import Q484.NodeVary.StoppingMoving
import Q484.Quant.Galois
namespace Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
theorem stopping_galois (k : ℕ) {d₀ : ℕ} {θ : Type} [Fintype θ] [DecidableEq θ]
    (T : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℚ)) (h : Fin d₀ → ℂ)
    (hT : T.det ≠ 0) (e : Fin d₀)
    {p b d : ℕ} (hd : d = Fintype.card (Fin (k+1) → (Fin d₀)))
    (he : h e ≠ 0)
    (hprime : p.Prime)
    (pool : ℕ → ℕ → Finset ℕ) [∀ r j, ∀ p : ↥(pool r j), Fact p.val.Prime]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : ∀ᶠ r in atTop, ∀ j < d, pool r j ⊆ primeWindowSet (window b r j) ∧
      δ * ((primeWindowSet (window b r j)).card : ℝ) ≤ ((pool r j).card : ℝ))
    (hbdef : b = 100 * d₀^(k+1) * (k+1)) {K : Type} [Field K] [NumberField K] :
    ∃ (den : ℕ) (L : Matrix (Fin d₀) (Fin d₀) (MvPolynomial θ ℤ)), 0 < den ∧
      (∀ x y, MvPolynomial.map (Int.castRingHom ℚ) (L x y) = den • T x y) ∧
    ∃ j q : ℕ → ℕ, Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop ∧
      Tendsto (fun r => Q484.Scales.degree b r (j r)) atTop atTop ∧
      (∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j)) (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (pool r (j r))) ∧
      PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (pool r (j r)) (q r))
        (fun r => degree b r (j r)) ∧
      ((fun r => Real.log ((2:ℝ)^Q484.Scales.count b r (j r))) =o[atTop]
        (fun r => Real.log (degree b r (j r) : ℝ))) ∧
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let P := fun r => pool r (j r)

    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (∀ u : θ → ℤ, ∀ᶠ r in atTop, ∀ p : ↥(P r),
        ((L.map (eval u)).det : ZMod p.val) ≠ 0 →
        ∃ (g : (E r ≃ₐ[K] E r)) (M : Matrix (Fin d₀) (Fin d₀) (ZMod p.val)) (c : ZMod p.val),
          (L.map (eval u)).map (Int.castRingHom (ZMod p.val)) = c • M ∧
          ∀ v, ρ r p g v = (tensorMatrix (k+1) M).mulVec v) →
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ((univ.filter (fun γ : (E r ≃ₐ[K] E r) => γ ≠ 1 ∧ moving (m := m r) S g h
            (degree b r (j r) : ℝ) (1/2) γ)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-exponent d₀ (k+1)) * (Module.finrank ℚ (E r) : ℝ)) →
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧
      ∀ᶠ n in atTop, StoppedAt T h (k+1) p (stageSize d (level b d (R n)) (j (R n)))
        (degree b (R n) (j (R n))) (sampledIndex (F (R n)) (P (R n)) (q (R n))) (F (R n)) ∧
        Metric.infDist (WithLp.toLp 2 (fun x : Fin (k+1) → Fin d₀ => ∏ i, h (x i)) :
          EuclideanSpace ℂ (Fin (k+1) → Fin d₀))
          (complexSpace (equationSpace ℚ (F (R n))) : Set _) ≤
          ((2:ℝ)^((stageSize d (level b d (R n)) (j (R n)))^5))⁻¹ := by
  obtain ⟨den,L,hden,hL,j,q,hN,hD,sel,scale,small,run⟩ :=
    stopping_moving k (fun _ : Unit => θ) (fun _ => T) (fun _ _ => ()) h (fun _ => hT)
      e hd he hprime pool hδ hδ1 hp hbdef (Module.finrank ℚ K : ℝ)
  refine ⟨den (),L (),hden (),hL (),j,q,hN,hD,sel,scale,small,?_⟩
  intro E _ _ _ _ _ _ _ P F W B _ hcpl ρ action models
  obtain ⟨_,R,ht,_,hs⟩ := run (G := fun r => E r ≃ₐ[K] E r) B hcpl ρ
    (fun i u => (action u).mono fun _ hr _ => hr) (by
      filter_upwards [models] with r hr
      intro inst haux hdv z
      obtain ⟨g,hg,hcount⟩ := hr haux hdv z
      refine ⟨g,hg,?_⟩
      rw [Q484.Quant.orbit_degree K (E r)] at hcount
      exact hcount)
  exact ⟨R,ht,hs⟩

#print axioms stopping_galois
end Q484.NodeVary
