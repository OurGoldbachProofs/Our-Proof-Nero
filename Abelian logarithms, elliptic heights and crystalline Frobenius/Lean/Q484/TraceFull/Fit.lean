import Q484.TraceFull.Conclusion
import Q484.TraceFull.LocalRing
import Q484.TraceFull.Residual
import Q484.TraceFull.Cost

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division IsDedekindDomain
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 4000000 in
theorem weightedFit (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (K : ↥places → Type) [∀ v, NormedField (K v)]
    (embed : ∀ v, F →+* K v) (hdense : ∀ v, DenseRange (embed v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (prime : ↥places → HeightOneSpectrum (𝓞 F)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation F x ≤ 1)
    (A : ((Fin t → U) × (Fin t → V)) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → U) × (Fin t → V)) → F)
    (P R B C : ℝ) (hp : 0 < P) (hr : 8 ≤ R) (hC : 0 ≤ C)
    (hq : (q : ℝ) ≤ 2 * P / 3)
    (htwo : ∀ v, (2 : ℝ) ^ (-(q : ℝ)) ≤ ‖embed v ((2 : F) ^ q)‖)
    (coeff : ∀ v, L → K v)
    (hfit : ∀ v j, ‖embed v (A j) - ∑ i, coeff v i * embed v (T v.val i j)‖ ≤
      (2 : ℝ) ^ (-P))
    (reference : ((Fin t → U) × (Fin t → V)) → ℝ) (a₀ : ℝ)
    (ξ : F) (hξ : ∀ v, ‖embed v ξ‖ ≤ (2 : ℝ) ^ (P / 3))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (orig : ‖traceVector reference - rawVector ξ A‖ ≤ a₀)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (sample : ↥places → L → Matrix U V F) (H : ↥places → L → ℝ)
    (env : ∀ v i, Q484.Local.jointEnvelope (fun z => ∃ r s, sample v i r s = z) (H v i))
    (ht : ∀ (v : ↥places) i r s, T v.val i (r,s) = ∏ k, sample v i (r k) (s k))
    (cost : ∀ v i, Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) +
      q + t * (H v i / Real.log 2) ≤ P * R ^ (B - 1))
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ (v : ↥places) i (σ : F →ₐ[ℚ] ℂ) r s,
      coord r s (X v.val i σ) = σ (sample v i r s))
    (M : ℝ) (hm : 0 ≤ M) (hx : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (u a : ℝ) (hn : (places.card : ℝ) * Fintype.card L ≤ (2 : ℝ) ^ a)
    (hsz : a + 1 + u ^ 390 ≤ P * R ^ B / 2)
    (D : ℝ) (hD : B + C + 3 < D)
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) :
    TraceConclusion q t places P R B C u a₀ good coord Y reference := by
  have hi (v : ↥places) (x : F) (hx : ‖embed v x‖ ≤ 1) : x ∈ nodeRing F v.val := by
    rw [← hprime v]
    exact nodeRing_hr (prime v) (embed v) (compat v) x hx
  obtain ⟨c,hres⟩ := all_fit_residual places (nodeRing F) K embed hdense ultra hi
    A T q ξ P hq hξ htwo coeff hfit
  have hsite : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) r s,
      σ (T v i (r,s)) = ∏ k : Fin t, coord (r k) (s k) (X v i σ) := by
    intro v hv i σ r s
    let w : ↥places := ⟨v,hv⟩
    change σ (T w.val i (r,s)) = _
    rw [ht w i r s, map_prod]
    exact Finset.prod_congr rfl (fun k _ => (site w i σ (r k) (s k)).symm)
  obtain ⟨lift,hG,herr,hl⟩ := weightedTrace fw q t places hs ξ A T c hres out
    P R B C hp (by linarith) good hconj hweight
    (grid_disc_bound q t places sample T H _ env ht cost)
    coord hc X hsite M hm hx hsize D Y he
  refine ⟨lift,fun j => (Algebra.trace ℚ F
    (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ),hl,hG,?_⟩
  intro rounded
  let model := fun v i => ∑ σ ∈ Finset.univ.filter (good v i),
    σ (lift v i) • sampleTensorFrob coord t (Y v i σ)
  exact rawApprox places (fun _ => Finset.univ) ξ A lift T reference rounded model
    (fun _ _ => discTraceError P R B C D) orig (fun v hv i _ => herr v hv i)
    le_rfl (add_le_add (add_le_add le_rfl (totalDiscExplicit places hp.le hr hC hD hn hsz)) le_rfl)

#print axioms weightedFit

end Q484.TraceFull
