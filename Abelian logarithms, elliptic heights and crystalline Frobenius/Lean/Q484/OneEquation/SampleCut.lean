import Q484.OneEquation.OrbitCut
import Q484.OneEquation.NodePower
import Q484.OneEquation.CutDistance
import Q484.OneEquation.CutScale
import Q484.OneEquation.CutBudget
import Q484.General.PolynomialH
import Q484.General.IntegralAnchor
namespace Q484.OneEquation
open Q484.General Q484.Stopping Q484.Criterion Q484.Readout Q484.NodeVary
open Q484.Scales Q484.MovingCompare Q484.Upper
open Filter Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {ι θ F : Type} [Fintype θ] [DecidableEq θ] [Fintype ι] [DecidableEq ι]
  [Field F] {d : ℕ}

theorem complex_at (σ : F →+* ℂ) (z : ι → ℂ) (g : MvPolynomial ι F) :
    eval₂Hom σ z g = aeval z (MvPolynomial.map σ g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf => simp only [map_mul, eval₂Hom_X', hf, map_X, aeval_X]

noncomputable def direction (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (σ : F →+* ℂ) (D : Matrix (Fin d) (Fin d) ℂ) (z : ι → ℂ) :=
  D.mulVec ((K.map (eval₂Hom σ z)).mulVec (σ ∘ e))

/-- A single cut works for every fixed size of the grid and every requested
precision. In particular the cut is chosen independently of the latter. -/
theorem sample_cut (k : ℕ) (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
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
    (B : ℕ) (t : ℝ) :
    ∀ᶠ r in atTop,
      let W := equationSpace ℚ (H r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      W ≠ ⊥ ∧ finrank ℚ W < finrank ℚ (equationSpace ℚ (H r)) ∧
      ∀ z : ι → ℂ, ‖z‖ ≤ (m r:ℝ)^B →
        Metric.infDist (WithLp.toLp 2 (tensorAction (k+1) (D * K.map (eval₂Hom σ z))
          (fun w => eval₂Hom σ z (polynomialH (k+1) K e f a w))) :
            EuclideanSpace ℂ (Fin (k+1) → Fin d)) (complexSpace W : Set _) ≤
          (2:ℝ)^(-(((m r:ℝ)*(deg r:ℝ)^(2*exponent d (k+1)))*smoothR (m r)^t)) := by
  obtain ⟨u,hB,hpow⟩ := nodePower K σ (k+1) B
  rw [complex_at] at ha
  have hcut := orbit_cut k T hT w (direction K e σ D) C s orbit (MvPolynomial.map σ f)
    (σ ∘ a) c b ha hb (fun z => (read z).trans (by rw [complex_at])) v₁ v₂ hi
    n m deg H hn stop u
  filter_upwards [hcut, scale.m_top.eventually hpow, cutScale scale d (k+1) t,
    scale.m_top.eventually (cutDistance_eventually d (k+1)),
    scale.m_top.eventually (eventually_ge_atTop 1)] with r h hp hscale hdist hm
  refine ⟨cut_ne_bot (H r) c h.1,h.2.1,?_⟩
  intro z hz
  obtain ⟨y,hy,err⟩ := h.2.2 z _ (hz.trans (pow_le_pow_right₀
    (by exact_mod_cast hm : (1:ℝ) ≤ m r) hB)) (hp z hz)
  rw [polynomialH_complex, complex_at σ z f, complex_at σ (σ ∘ a) f]
  apply le_trans _ hscale
  exact hdist (H r) c hy err

#print axioms sample_cut
end Q484.OneEquation
