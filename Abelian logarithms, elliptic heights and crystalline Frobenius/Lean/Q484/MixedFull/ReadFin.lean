import Q484.Main.Orbit

namespace Q484.Mixed
open Q484.Readout Q484.Main

theorem sample_readout_fin {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (e : Fin d ≃ Letter ι) (f : MvPolynomial ι ℚ) (r : ℕ)
    (hr : f.totalDegree ≤ r) (τ : ℂ) (U : Matrix ι ι ℂ)
    {m : ℕ} (hm : m = Fintype.card ι * r) :
    ∃ c : (Fin m → Fin d) → ℚ, ∀ z : ι → ℂ,
      continuousRationalFunctional ℂ c (pureCoordinates m (periodVector τ U z ∘ e)) =
        U.det ^ r * MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) z f := by
  subst m
  obtain ⟨c, hc⟩ := sample_readout f r hr τ U
  let words := Equiv.arrowCongr (Equiv.refl (Fin (Fintype.card ι * r))) e
  refine ⟨c ∘ words, fun z => ?_⟩
  refine Eq.trans ?_ (hc z)
  exact Equiv.sum_comp words (fun w => (c w : ℂ) * sample _ τ U z w)

end Q484.Mixed
