import Q484.Spectral.SweepGridSum

namespace Q484.Spectral
open Real Filter Topology
open scoped Classical
noncomputable section

variable {r R : ℕ} {w M A L l u C δ T cost : ℝ}

def gridUniformCost (r R : ℕ) (M A L l u C δ T : ℝ) :=
  sSup (Set.range (gridAllowance r R M A L l u C δ)) +
    T * (log (Fintype.card (GridProfile r R l u)) / log 2)

theorem GridTensorSum.uniform (G : GridTensorSum r R M A L l u C δ T cost)
    (hl : 0 ≤ l) (hu : 0 ≤ u) :
    cost ≤ gridUniformCost r R M A L l u C δ T := by
  apply G.total hl hu
  intro p
  exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self p)

def sweepOfUniformGrid (r : ℕ) (w M A L l u C δ T : ℝ) (ht : 0 ≤ T)
    (hl : 0 ≤ l) (hu : 0 ≤ u) (flux loss : ℕ → ℝ)
    (small : Tendsto (fun R => loss R / (R : ℝ)^(r+2)) atTop (𝓝 0))
    (mesh : ∀ᶠ (R : ℕ) in atTop, (R : ℝ)^(r+2) * w ≤ flux R + (R : ℝ)^(r+2) * (C*δ))
    (boundary : ∀ᶠ (R : ℕ) in atTop,
      flux R ≤ gridUniformCost r R M A L l u C δ T + loss R) :
    SweepEstimates w M A L l u C δ := by
  refine sweepOfGrid r w M A L l u C δ T ht hl hu flux
    (fun R => gridUniformCost r R M A L l u C δ T) loss small mesh boundary ?_
  refine Eventually.of_forall fun R x hx => add_le_add ?_ le_rfl
  obtain ⟨p,hp⟩ := sweepProfiles_nonempty (C := Fin r → Fin R) (I := Fin (R^3)) hl hu
  apply csSup_le
  · exact ⟨_, ⟨⟨p,hp⟩, rfl⟩⟩
  rintro _ ⟨q,rfl⟩
  exact hx q

end
end Q484.Spectral

