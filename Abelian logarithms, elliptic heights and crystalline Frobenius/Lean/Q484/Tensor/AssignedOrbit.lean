import Q484.Upper.ChainData
import Q484.Tensor.AssignedBlocks

namespace Q484.Tensor
open Q484.Upper Q484.Compression Q484.Spectral Q484.Quant

set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

/-- An orbit chain in the state order used by the signed polynomial.
Each station gets one correction, independent of the rest of the word. -/
theorem assigned_orbit_chain {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {base : Entry s d → K}
    {model : Entry s d → ℂ} {P : ℝ} (D : ChainData τ g base model P) :
    letI := D.finX
    letI := D.decX
    letI := D.finH
    letI := D.decH
    letI := D.finA
    letI := D.decA
    letI := D.finI
    letI := D.decI
    let J := inclusion (assignedEquiv D.H D.A D.I).toEmbedding
    arrayNorm ((fun j => orbitEmbedding τ g (base j)) - model) ≤ (2 : ℝ) ^ (-P) ∧
    ∃ C : D.S → Matrix (Fin (Fintype.card D.A) × (D.I × D.H))
        (Fin (Fintype.card D.A) × (D.I × D.H)) ℂ,
      (∀ a, (C a).rank ≤ (D.corr a).rank +
        (((D.terms a).map fun t => if t.2.isEmpty then
          Fintype.card ((D.H × D.A) × D.I) - Fintype.card D.X else 0).sum +
          ((D.terms a).map fun t => (t.2.map fun l =>
            (D.i * D.V l * D.p - repeatedBlock D.I (Matrix.blockDiagonal (D.M l))).rank).sum).sum)) ∧
      model = orbitSlice (fun a => assignedBlocks (repeatedInput D.I
        (fun b => station (fun l => D.M l ((Fintype.equivFin D.A).symm b)) (D.terms a))) + C a)
        D.word (D.out * D.p * J.transpose) (J * (D.i * D.input)) := by
  letI := D.finX
  letI := D.decX
  letI := D.finH
  letI := D.decH
  letI := D.finA
  letI := D.decA
  letI := D.finI
  letI := D.decI
  intro J
  obtain ⟨hb, C, hr, he⟩ := orbit_chain τ g base D.U D.V D.terms D.corr D.word D.out D.input
    D.actual D.i D.p D.hip D.M D.B D.R D.stationBudget D.C D.x D.y D.z D.loss P
    D.hB D.hd D.hp D.hc D.h D.hu D.hv D.ho D.hi D.hs D.hw D.hcost D.hprec
  refine ⟨D.bound, fun a => J * C a * J.transpose, fun a =>
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (hr a)), ?_⟩
  refine D.realization.trans (he.trans ?_)
  rw [← orbitSlice_relabel (assignedEquiv D.H D.A D.I)]
  simp only [repeatedBlock_assigned_add]
  <;> rfl

end Q484.Tensor
