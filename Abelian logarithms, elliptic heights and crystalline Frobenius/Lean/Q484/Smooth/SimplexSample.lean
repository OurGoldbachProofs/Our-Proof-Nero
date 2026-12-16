import Q484.Smooth.SimplexFourier
import Q484.Smooth.SimplexInterpolation
import Q484.Smooth.SimplexInterpolationNorm
import Q484.Smooth.MultiJetSample

namespace Q484.Smooth

variable {G K : Type*} [Group G] [Fintype G] [Field K]
    (τ : K →+* ℂ) (χ : G → G →* Kˣ) (J : ℕ) {d N : ℕ} [NeZero N]

noncomputable def simplexSampleU (M : Matrix (Fin d) (Fin d) ℂ) (q : G → Fin d → ZMod N) :
    Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ :=
  multiSampleU (simplexP τ χ) (fun g => simplexNode M (q g))

noncomputable def simplexSampleD (D : Matrix (Fin d) (Fin d) ℂ) (q : G → Fin d → ZMod N) :
    Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ :=
  multiSampleD (simplexQ τ χ) (fun g => simplexInverse (simplexInterpolant D (q g)))

theorem simplexSamplePair [CharZero K] [DecidableEq G]
    (M D : Matrix (Fin d) (Fin d) ℂ) (q : G → Fin d → ZMod N)
    (hχ : Function.Injective χ) (hDM : D * M = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B)
    (hH : 0 ≤ H) (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H) :
    simplexSampleD τ χ J D q * simplexSampleU τ χ J M q = 1 ∧
    simplexSampleU τ χ J M q * simplexSampleD τ χ J D q = 1 ∧
    (∀ y i, ‖simplexSampleU τ χ J M q y i‖ ≤ Real.exp (J * H)) ∧
    (∀ i y, ‖simplexSampleD τ χ J D q i y‖ ≤ simplexLoss d J B) ∧
    (∀ a y f, simplexSampleU τ χ J M q (a,y) f =
      simplexP τ χ y f.2 * multiJetColumn J (simplexNode M (q f.2) f.1) a) := by
  obtain ⟨hQ,hp,hq⟩ := simplexFourier τ χ hχ
  let z := fun g (i : JetIndex d J) => simplexNode M (q g) i
  let L := fun g => simplexInverse (J := J) (simplexInterpolant D (q g))
  obtain ⟨du,ud⟩ := multiSample_inverse (simplexP τ χ) (simplexQ τ χ) z L hQ
    (fun g => simplexInterpolant_inverse M D hDM (q g))
  exact ⟨du, ud, multiSample_bounds (simplexP τ χ) (simplexQ τ χ) z L hH hr
    (fun g i => simplexNode_bound M (q g) i hM) hp hq
    (fun g => simplexInterpolant_bound D (q g) hB hD)⟩

end Q484.Smooth
