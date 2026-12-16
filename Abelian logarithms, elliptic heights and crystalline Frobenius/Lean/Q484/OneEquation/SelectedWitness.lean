import Q484.OneEquation.Comparison
import Q484.NodeVary.StoppingGalois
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

variable {L : Type} [Field L]

theorem selected_witness (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ)
    (T : Matrix (Fin d) (Fin d) (MvPolynomial θ ℚ)) (hT : T.det ≠ 0)
    (w : Fin d → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z, ∃ u : θ → ℂ, direction K e σ D z =
      (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C*(1+‖z‖)^s)
    (f : MvPolynomial ι F) (hf : f ≠ 0) (c : (Fin (k+1) → Fin d) → ℚ)
    (b : ℂ) (hb : b ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c (polynomialSample (k+1) K e σ D z) =
      b * eval₂Hom σ z f)
    (v₁ v₂ : ι → ℂ) (hi : LinearIndependent ℂ ![direction K e σ D v₁, direction K e σ D v₂])
    {p h dim : ℕ} {j q m : ℕ → ℕ} {P : ℕ → Finset ℕ} {i₀ : Fin d}
    (hd : dim = d^(k+1)) (hh : 0 < h)
    (hn : Tendsto (fun r => stageSize dim (level h dim r) (j r)) atTop atTop)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt (fun _ => i₀) (fun x => ∏ i, w (x i))
      (symmetryForms (Fin d) (k+1)) (k+1) p h dim r (j r) (q r) (P r))
    (scale : PaperScale m (fun r => Q484.Scales.degree h r (j r)))
    {R : ℕ → ℕ} (hR : Tendsto R atTop atTop)
    (stop : ∀ᶠ r in atTop, StoppedAt T w (k+1) p (stageSize dim (level h dim (R r)) (j (R r)))
      (Q484.Scales.degree h (R r) (j (R r))) (m (R r)) (Q484.General.stageSystem (fun x => ∏ i, w (x i))
        (symmetryForms (Fin d) (k+1)) dim (level h dim) (cutoff h) (R r) (j (R r))))
    (τ : F →+* L) (Γ : ι → L) (hdet : (K.map (eval₂Hom τ Γ)).det = 1)
    (zero : eval₂Hom τ Γ f = 0) :
    ∃ A : (Fin (k+1) → Fin d) → MvPolynomial ι F,
      (fun w => eval₂Hom τ Γ (A w)) = pureCoordinates (k+1) (τ ∘ e) ∧
      ∀ (B : ℕ) (t : ℝ), ∃ᶠ r in atTop, ¬ p ∣ m r ∧
        ∃ S : AddSubgroup ((Fin (k+1) → Fin d) → ZMod ((m r)^(k+1))), S.index = m r ∧
          (∀ [NeZero ((m r)^(k+1))] [Fintype S],
            sampledBounds (fun x => ∏ i, w (x i)) (m r) (k+1) ((m r)^(k+1)) S) ∧
          GridTest (k+1) K σ D A (m r) (Q484.Scales.degree h r (j r)) B t S := by
  have pay := cutBudget hd (Nat.succ_pos k) hh c sel
  obtain ⟨A,hA,test⟩ := comparison_witness k K e σ D T hT w C s orbit f hf c b hb read
    v₁ v₂ hi (fun r => Q484.General.stageSystem (fun x => ∏ i, w (x i)) (symmetryForms (Fin d) (k+1))
      dim (level h dim) (cutoff h) (R r) (j (R r))) (hn.comp hR) (scale.comp hR) stop
      (hR.eventually pay) τ Γ hdet zero
  refine ⟨A,hA,?_⟩
  intro B t he
  obtain ⟨r,h₁,h₂⟩ := ((test B t).and (hR.eventually he)).exists
  exact h₂ h₁

#print axioms selected_witness
end Q484.OneEquation
