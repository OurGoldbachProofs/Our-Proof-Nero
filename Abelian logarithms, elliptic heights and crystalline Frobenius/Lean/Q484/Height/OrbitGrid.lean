import Q484.Height.MarkTensor
import Q484.Height.MarkedCriterion

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section

variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- Invariance under the Heisenberg family replaces an operator and
an orbit equality for each node. The approximation of the initial
tensor and the arithmetic bounds are still required. -/
theorem grid_from_invariance
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (N : ℕ) (m : Option (Fin N) → MarkIndex I J → ℂ)
    (ha : m none = fun i => (a i : ℂ)) (d : Option (Fin N) → ℂ)
    (W : Submodule ℂ (MarkPower I J r))
    (stable : ∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W)
    (w : MarkPower I J r) (hw : w ∈ W) (δ : ℝ)
    (bounds :
      let h := pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0)
      let Z := fun i => markedSample r U (m i)
      ∀ (u : Option (Fin N) → I → ℂ × ℂ) (c : Option (Fin N) → J → ℂ),
        let T := fun i => tensorAction (2*r) (markMatrix fst snd e n (u i) (c i))
        (∀ i, Z i = T i h) →
          ‖Φ‖ * (‖T none‖ * ‖h - w‖) < ‖Φ (Z none)‖ / 2 ∧
          ∀ i, (1 + ‖Φ‖ / (‖Φ (Z none)‖ / 2) *
            (‖Z none‖ + ‖T none‖ * ‖h - w‖)) *
            (‖d i‖ * (‖T i‖ * ‖h - w‖ +
              ‖aeval (m i) p / aeval (m none) p‖ * (‖T none‖ * ‖h - w‖))) ≤ δ)
    (D : TraceData fp W Φ d (fun i => aeval (m i) p)
      (fun i => markedSample r U (m i)) none δ) :
    Nonempty (MarkedGrid U p fp a r Φ) := by
  choose u c hu using fun i => marked_tensor_orbit r fst snd e n U v z hn hU (m i)
  obtain ⟨hb, hp⟩ := bounds u c hu
  exact ⟨⟨N, m, ha, d, W, fun i => tensorAction (2*r) (markMatrix fst snd e n (u i) (c i)),
    fun i => stable (u i) (c i), pureCoordinates (2*r) (markNormalized fst snd e n U v z 0 0),
    hu, w, hw, δ, hb, hp, D⟩⟩

end
end Q484.Height
