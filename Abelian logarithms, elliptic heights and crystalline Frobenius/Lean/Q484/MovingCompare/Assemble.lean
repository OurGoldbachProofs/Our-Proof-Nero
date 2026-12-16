import Q484.MovingCompare.Realization

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Quant Q484.Readout Q484.Smooth
open Real NumberField Finset Polynomial
open scoped NumberField Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]

theorem Realization.build {event : (K ≃ₐ[F] K) → Prop}
    {u q : ℕ} {W P threshold : ℝ} (R : Realization event u W P)
    (cost : CostProfile u W q P threshold)
    (hne : (badSet event).Nonempty) : Nonempty (NodeData event threshold) := by
  letI : Nonempty (↥(badSet event) × Bool) := ⟨⟨hne.choose,hne.choose_spec⟩, true⟩
  let z := R.wave
  let p := R.plane
  have hzero : 1 ∉ badSet event := fun h => (mem_filter.mp h).2.1 rfl
  have hu : 0 < u := by
    have hx := cost.hu
    exact_mod_cast (show (0:ℝ) < u by linarith)
  have hdeg : (Module.finrank ℚ K : ℝ) ≤ (2 : ℝ)^W := by
    have hp : (0 : ℝ) < Module.finrank ℚ K := by
      exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    exact (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hp).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) R.hfield)
  obtain ⟨hbase, hall, hτ, hI, herr⟩ := R.grid.control hu
  obtain ⟨budget, loss⟩ := cost.control R.t R.ht.le
  have hcost := budget R.s R.grid.bits _ _ _ _ p.hs R.grid.hbits R.grid.hn
    R.grid.hlog R.hfield R.hdisc
  have hloss := loss _ ((2 : ℝ)^((u : ℝ)+1)) ((2 : ℝ)^W)
    ((2 : ℝ)^((u : ℝ)-(u : ℝ)^400)) R.roundErr (Nat.cast_nonneg _)
    (by positivity) (by positivity) (by positivity) hdeg le_rfl le_rfl le_rfl R.hround
  have degree := weightedDegree R.t R.L R.wt z.M z.A z.B z.n z.l z.m z.r
    z.hq z.hM z.hL z.hR z.degree
  refine ⟨@NodeData.mk K F inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance event threshold
    p.Ω (↥(badSet event) × Bool) inferInstance inferInstance p.instΩ R.τ R.i R.hi R.L R.s R.d R.t R.grid.hd
    p.diam p.a u ((sqrt (1 + 4 * (((u:ℝ) ^ 20)⁻¹)^2) - 1) / 2) p.ha p.φ p.ψ p.unitφ p.mono p.restrict p.unit p.add p.atg
    z.poly R.b q R.hb cost.hq ((2 : ℝ)^(-((u : ℝ)^350))) (4 * (u:ℝ)^102) cost.hA (cost.hbig R.b R.hw) cost.htol cost.hsmall
    cost.hu R.ht.ge rfl R.N R.hL (weightCard R.τ R.i R.hi _ hzero R.hK)
    p.haU R.hN degree p.x p.C p.H (log R.d / log 2) p.hs p.h0 p.hend p.hx
    p.hmono p.hdim p.hgap p.hcost₀ p.assigned
    p.scalar R.cover R.base hbase R.model P ((2:ℝ)^((u:ℝ)-(u:ℝ)^400)) ((2:ℝ)^W) ((2:ℝ)^((u:ℝ)+1)) R.roundErr cost.hP (by positivity) ?_⟩
  exact ⟨⟨R.grid.G,R.grid.ne,R.grid.clears,hcost⟩,R.chain,hall,hτ,hI,herr,
    fun ξ _ => R.rounding ξ,hloss,⟨rfl,p.ideal⟩,p.size.1,cost.hfinal _ p.size.2⟩

end
end Q484.MovingCompare



