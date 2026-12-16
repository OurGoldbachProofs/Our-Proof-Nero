import Q484.OneEquation.SampleCut
import Q484.Tensor.Relabel
open Q484.Main
namespace Q484.OneEquation
open Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Q484.Scales Q484.MovingCompare Q484.Upper
open Filter Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {ι θ F : Type} [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι]
  [Field F] {d : ℕ}

theorem selected_cut (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ)) (hT : T.det ≠ 0)
    (w : Fin d → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, direction K e σ D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F) (a : ι → F) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (ha : eval₂Hom σ (σ ∘ a) f ≠ 0) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K e σ D z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K e σ D v₁, direction K e σ D v₂])
    {p : ℕ} {n m deg : ℕ → ℕ} (H : ℕ → Set ((Fin (k+1) → Fin d) → ℤ))
    (hn : Tendsto n atTop atTop) (scale : PaperScale m deg)
    (stop : ∀ᶠ r in atTop, StoppedAt T w (k+1) p (n r) (deg r) (m r) (H r))
    (budget : ∀ᶠ r in atTop, ∀ {N : ℕ} (S' : AddSubgroup ((Fin (k+1) → Fin d) → ZMod N)),
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W ≠ ⊥ → deg r ≤ (S' ⊔ (MovingCompare.lattice W).toAddSubgroup.map (reduceIntegral N)).index →
        satisfies S' (deg r:ℝ) (1/2) W) :
    (∀ᶠ r in atTop, ¬ p ∣ m r ∧
      ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
        (∀ [NeZero ((m r)^(k+1))] [Fintype S],
          sampledBounds (fun x => ∏ i, w (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
        ∀ g : (Matrix (Fin d) (Fin d) (ZMod ((m r)^(k+1))))ˣ,
          satisfies (Q484.Tensor.relabelGroup g S) (deg r:ℝ) (1/2)
            (equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c))) ∧
    ∀ B : ℕ, ∀ t : ℝ,
    ∀ᶠ r in atTop,
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      ∀ z : ι → ℂ, ‖z‖ ≤ (m r:ℝ)^B →
        Metric.infDist (WithLp.toLp 2 (tensorAction (k+1) (D * K.map (eval₂Hom σ z))
          (fun w => eval₂Hom σ z (polynomialH (k+1) K e f a w))) :
            EuclideanSpace ℂ (Fin (k+1) → Fin d)) (complexSpace W : Set _) ≤
          (2:ℝ)^(-(((m r:ℝ)*(deg r:ℝ)^(2*exponent d (k+1)))*smoothR (m r)^t)) := by
  have cut := sample_cut k K e σ D T hT w C s orbit f a c b ha hb read v₁ v₂ hi H hn scale stop
  refine ⟨?_,fun B t => (cut B t).mono fun _ h => h.2.2⟩
  filter_upwards [stop, budget, cut 0 0] with r hs pay h
  obtain ⟨_,_,hp,_,_,_,S,hindex,cond,lower⟩ := hs
  refine ⟨hp,S,hindex,cond,fun g => pay _ h.1 ?_⟩
  exact lower (Q484.Tensor.tensorRelabel (k+1) g) _ h.2.1

#print axioms selected_cut
end Q484.OneEquation
