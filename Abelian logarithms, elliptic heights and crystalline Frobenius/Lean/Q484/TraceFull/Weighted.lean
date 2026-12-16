import Q484.TraceFull.Disc
import Q484.TraceFull.Bound
import Q484.Division.Disc
import Q484.Quant.SmallDisc
import Q484.Upper.NodeLocal
import Q484.Spectral.TraceBridge

namespace Q484.TraceFull
open NumberField Q484.Upper Q484.Criterion Q484.Quant Q484.Spectral Q484.Tensor
open Q484.Readout Q484.Division
open scoped NumberField Classical

variable {F U V L : Type} [Field F] [NumberField F] [Fintype U] [Fintype V]
  [DecidableEq U] [DecidableEq V] [Fintype L] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

set_option maxHeartbeats 3400000 in
theorem weightedTrace (fw : Q484.Local.complexBallApproximation F)
    (q t : ℕ) (places : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ places, v.IsMaximal)
    (ξ : F) (A : ((Fin t → U) × (Fin t → V)) → F)
    (T : Ideal (𝓞 F) → L → ((Fin t → U) × (Fin t → V)) → F)
    (c : Ideal (𝓞 F) → L → F)
    (res : ∀ M ∈ places, M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F)
        (ξ * (A j - ∑ i, c M i * T M i j)))
    (out : ∀ M : Ideal (𝓞 F), M.IsMaximal → M ∉ places → ∀ j,
      localMultiple (2 ^ q) (nodeRing F M : Set F) (ξ * A j))
    (P R B C : ℝ) (hp : 0 < P) (hr : 2 ≤ R)
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    (hconj : ∀ v ∈ places, ∀ i σ, good v i σ → good v i (conjEmbedding σ))
    (hweight : ∀ v ∈ places, ∀ i, R ^ (-C) * (Module.finrank ℚ F : ℝ) ≤
        ((Finset.univ.filter (good v i)).card : ℝ))
    (hdisc : ∀ v ∈ places, ∀ i, ∀ ht : ∃ j, T v i j ≠ 0,
      discCost (shiftFraction q (T v i) ht) ≤ P * R ^ (B - 1))
    (coord : U → V → Z →L[ℂ] ℂ) (hc : ∀ u v, ‖coord u v‖ ≤ 1)
    (X : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (site : ∀ v ∈ places, ∀ i (σ : F →ₐ[ℚ] ℂ) r s,
      σ (T v i (r,s)) = ∏ k : Fin t, coord (r k) (s k) (X v i σ))
    (M : ℝ) (hm : 0 ≤ M) (hx : ∀ v ∈ places, ∀ i σ, ‖X v i σ‖ ≤ M)
    (hsize : Real.logb 2 (1 + (Fintype.card (F →ₐ[ℚ] ℂ) : ℝ)) +
      Real.logb 2 (1 + Real.sqrt (Fintype.card ((Fin t → U) × (Fin t → V)))) +
      (t : ℝ) * Real.logb 2 (2 + M) ≤ P * R ^ (B - 1))
    (D : ℝ) (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Z)
    (he : ∀ v ∈ places, ∀ i σ, good v i σ →
      ‖X v i σ - Y v i σ‖ ≤ (2 : ℝ) ^ (-(P * R ^ D))) :
    ∃ lift : Ideal (𝓞 F) → L → F,
      (∀ j, ∃ n : ℤ, (Algebra.trace ℚ F
        (rawTraceArray places (fun _ => Finset.univ) ξ A lift T j) : ℝ) = 2 ^ q * (n : ℝ)) ∧
      (∀ v ∈ places, ∀ i, ‖rawVector (lift v i) (T v i) -
        ∑ σ ∈ Finset.univ.filter (good v i), σ (lift v i) • sampleTensorFrob coord t (Y v i σ)‖ ≤
          discTraceError P R B C D) ∧
      ∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i),
        ‖σ (lift v i)‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2)) := by
  have hr' : 0 < R := by linarith
  have hδ : (2 : ℝ) ^ (-(P * R ^ D)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (by positivity))
  let valid := fun v i (z : F) =>
    ‖rawVector z (T v i) -
      ∑ σ ∈ Finset.univ.filter (good v i), σ z • sampleTensorFrob coord t (Y v i σ)‖ ≤
        discTraceError P R B C D ∧
    ∀ σ ∈ Finset.univ.filter (good v i), ‖σ z‖ ≤ (2 : ℝ) ^ (P * R ^ (B + C + 2))
  have sel : ∀ v ∈ places, ∀ i, ∀ a : F, ∃ z, z - a ∈ sampleShift q (nodeRing F) (T v i) ∧
      valid v i z := by
    intro v hv i a
    obtain ⟨bad,budget⟩ := sampleBounds (good v i) (X v i)
      (Fintype.card ((Fin t → U) × (Fin t → V))) t P R B D M _ hm (hx v hv i)
      (by positivity : 0 ≤ (2 : ℝ) ^ (-(P * R ^ D))) le_rfl hsize
    exact discSampleWeighted q t (nodeRing F) (T v i) (good v i) (hconj v hv i)
      P R B C D _ hp hr (hweight v hv i) le_rfl (fun m _ => nodeRing_mem F m)
      (discCover_of_fw fw) (hdisc v hv i) coord hc (X v i) (Y v i) (site v hv i)
      (by positivity) hδ (fun σ h => he v hv i σ (Finset.mem_filter.mp h).2) bad budget a
  obtain ⟨lift,hzero,hcong,hvalid⟩ := sample_grid_lifts q ξ places (nodeRing F) T hs
    (nodeRing_loc F) valid sel c
  let data : SmallLocalData (0 : F) F ((Fin t → U) × (Fin t → V)) q (nodeRing F) := {
    L := L
    s := places
    samples := fun _ => Finset.univ
    ξ := ξ
    A := A
    lift := lift
    T := T
    c := c
    D := fun m v i => sampleDenominator (nodeRing F m) (T v i)
    hden := fun _ _ _ _ _ _ _ hb j => hb j
    hzero := fun m hm v hv hne i _ => hzero m hm v hv hne i
    hcong := fun m hs hm i _ => hcong m hs hm i
    hres := fun _ => res
    residual := res
    hout := out }
  exact ⟨lift,fun j => traceFromLocalRings q _ _ (nodeRing_frac F) (data.unconditional j),
    fun v hv i => (hvalid v hv i).1,fun v hv i => (hvalid v hv i).2⟩

end Q484.TraceFull
