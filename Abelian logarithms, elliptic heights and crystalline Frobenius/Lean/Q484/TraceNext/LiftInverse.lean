import Q484.Smooth.SimplexSample

namespace Q484.TraceNext
open Q484.Smooth

theorem liftInverse {α β G : Type} [Group G] [Fintype G] [DecidableEq G]
    {N d : ℕ} [NeZero N] (J₀ : ℕ)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1)
    (qG : α × β → G → Fin d → ZMod N)
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r)) :
    ∀ r : α × β,
      simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r) *
      simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r) = 1 := by
  intro r
  obtain ⟨hQ,_,_⟩ := simplexFourier (RingHom.id ℂ) (χ r) (hχ r)
  exact (multiSample_inverse (simplexP (RingHom.id ℂ) (χ r))
    (simplexQ (RingHom.id ℂ) (χ r))
    (fun g (i : JetIndex d J₀) => simplexNode (M₀ r.1) (qG r g) i)
    (fun g => simplexInverse (J := J₀) (simplexInterpolant (D' r.1) (qG r g))) hQ
    (fun g => simplexInterpolant_inverse (M₀ r.1) (D' r.1) (hDM r.1) (qG r g))).2

end Q484.TraceNext
