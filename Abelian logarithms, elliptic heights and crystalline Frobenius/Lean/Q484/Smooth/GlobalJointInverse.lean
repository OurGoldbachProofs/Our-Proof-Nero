import Q484.Smooth.SimplexSample
import Q484.Smooth.JointSampling
namespace Q484.Smooth

theorem globalJointInverse {R G K : Type} [Fintype R] [DecidableEq R]
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    {N d : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : R → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (M D : R → Matrix (Fin d) (Fin d) ℂ) (q : R → G → Fin d → ZMod N)
    (hDM : ∀ r, D r * M r = 1) :
    jointMatrix (fun r => simplexSampleU τ (χ r) J (M r) (q r)) *
      jointMatrix (fun r => simplexSampleD τ (χ r) J (D r) (q r)) = 1 := by
  apply jointMatrix_mul
  intro r
  obtain ⟨hQ,_,_⟩ := simplexFourier τ (χ r) (hχ r)
  exact (multiSample_inverse (simplexP τ (χ r)) (simplexQ τ (χ r))
    (fun g (i : JetIndex d J) => simplexNode (M r) (q r g) i)
    (fun g => simplexInverse (J := J) (simplexInterpolant (D r) (q r g))) hQ
    (fun g => simplexInterpolant_inverse (M r) (D r) (hDM r) (q r g))).2

end Q484.Smooth
