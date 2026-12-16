import Q484.Height.Residual
import Q484.Height.ScaleBounds
import Q484.Height.PolyGrowth

namespace Q484.Height
open Q484.Crystal Q484.Readout Q484.Criterion Q484.Main MvPolynomial Filter
noncomputable section
variable {I J K : Type} [Field K] [CharZero K]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- The polynomial and the integer anchor are fixed first. Arbitrarily
large stopping indices suffice, with one growth exponent for the nodes. -/
theorem grids_of_residuals
    (fst snd : J → I) (e n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : J → ℂ) (x : MarkIndex I J → K)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (A₀ V Z : ℝ) (hA₀ : 0 ≤ A₀) (hu : ∀ a b, ‖U a b‖ ≤ A₀)
    (hv : ∀ i, ‖v i‖ ≤ V) (hZ : ∀ j, ‖z j‖ ≤ Z)
    (available : ∀ p : MvPolynomial (MarkIndex I J) ℚ, p ≠ 0 → aeval x p = 0 →
      ∀ a : MarkIndex I J → ℤ, aeval (fun i => (a i : ℂ)) p ≠ 0 →
      ∀ (r : ℕ) (c : (Fin (2*r) → Col I J) → ℚ),
        (∀ y, continuousRationalFunctional ℂ c (markedSample r U y) =
          U.det ^ r * aeval y p) →
        ∃ b : ℕ, ∀ L : ℕ, ∃ l ≥ L,
          Nonempty (MarkedResidual fst snd e n U v z p (aeval x p) a r
            (continuousRationalFunctional ℂ c) b l)) :
    HasMarkedGrids U x := by
  intro p hp hz a ha r c hc
  let y := fun i => (a i : ℂ)
  let Φ := continuousRationalFunctional ℂ c
  have hne : Φ (markedSample r U y) ≠ 0 := by
    rw [show Φ (markedSample r U y) = _ from hc y]
    exact mul_ne_zero (pow_ne_zero _ hU) ha
  obtain ⟨b,levels⟩ := available p hp hz a ha r c hc
  obtain ⟨d,hd⟩ := polyGrowth p (aeval y p) b
  obtain ⟨s,hs⟩ := marked_scale_bounds n e A₀ V Z ‖U.det‖ b r (Fintype.card (Col I J))
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((eventually_anchor_bounds Φ (markedSample r U y) hne).and (hd.and hs))
  let B := b + d + s + 1
  obtain ⟨l,hl,⟨D⟩⟩ := levels (32 + L + B)
  have hlk := D.lower
  have hk : 1 ≤ (D.k : ℝ) := by exact_mod_cast (show 1 ≤ D.k by omega)
  obtain ⟨anc,rat,C,hC,he,hin,cu,cc,scale⟩ := hL D.k (by omega)
  obtain ⟨hφ,hy,hm⟩ := anc B (by unfold B; omega)
  have eq : D.m none = y := D.anchor
  rw [← eq] at hy hm rat
  refine grid_at_scale r fst snd e n U v z hn hU p (aeval x p) a Φ
    D.N D.m D.anchor D.d D.W D.stable D.T D.E D.A D.R D.ε l D.k B
    (by omega) hlk D.upper (by omega) D.kernel D.pivot D.embedded D.det D.pos
    D.adj D.residual (by simpa using D.small) hφ hy hm ?_ ?_
    A₀ V Z ((D.k:ℝ)^b) C hA₀ hu D.node hv hZ hC he hin cu cc ?_ D.trace
  · exact fun i => (D.weight i).trans (pow_le_pow_right₀ hk (by unfold B; omega))
  · exact fun i => (rat (D.m i) (D.node i)).trans (pow_le_pow_right₀ hk (by unfold B; omega))
  · exact scale.trans (pow_le_pow_right₀ hk (by unfold B; omega))

end
end Q484.Height
