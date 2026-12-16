import Q484.Spectral.PlanarTheorem

namespace Q484.Upper
open Q484.Spectral

/-- Specialize the six station hypotheses of assembleCoordinates together.
The external planar systems are fixed before the chain parameters are chosen. -/
theorem withPlanarInput {Γ : Type} (P : PlanarInput Γ)
    {s d : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    (hd : 0 < d) (t : ℕ) {target : Prop}
    (assemble : ∀ {Λ : Type} [Nonempty Λ] (S : StationFamily s U Λ),
      (∀ p q r v, cartesianLength q r ≤ S.Δ {p,q,r,v}) →
      (∀ p q r v, S.Δ {p,q,r,v} ≤
        cartesianLength p q + cartesianLength q r + cartesianLength r v) →
      S.localExtension → S.wireValues → S.diagonals d t → S.comparison d t → target) :
    target := by
  letI := P.inhabitedSystems
  let S := P.stations hs hu hsU
  exact assemble S P.lower P.tree
    (S.localExtension_of_supportLaw P.support) (S.wireValues_of_allWires P.binary)
    (S.diagonals_of_whole P.shared d t) (S.comparison_of_whole P.comparison hd t)

end Q484.Upper
