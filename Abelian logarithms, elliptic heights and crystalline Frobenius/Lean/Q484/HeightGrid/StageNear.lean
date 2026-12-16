import Q484.HeightGrid.PivotNear
import Q484.Height.StageGrid

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping MvPolynomial Filter
open scoped Classical
variable {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 3500000 in
theorem stage_near
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ (H : ℕ → ℤ) (ε : ℕ → ℝ) (j : ℕ),
      (∀ i < j, H i ≤ ((2^(l^4) : ℕ) : ℤ) ∧ ε i ≤ ((2:ℝ)^(2*l^5))⁻¹) →
      let W := markedStage r (markNormalized fst snd e n U v z 0 0) H ε j
      (∀ u c, ∀ x ∈ W, tensorAction (2*r) (markMatrix fst snd e n u c) x ∈ W) →
      ∀ k : ℕ, l ≤ k → k ≤ 2*l → ∀ L : ℕ, L ≤ k^D →
      W ⊓ LinearMap.ker Φ.toLinearMap < W ∧
      ∃ y : (MarkParam I J → Fin L) → MarkPower I J r, (∀ i, y i ∈ W) ∧
        (∀ i, Φ (y i) = 0) ∧
        (∀ i, ‖gridTensor fst snd r U p a (some i) - y i‖ ≤ ((2:ℝ)^(k^4))⁻¹) := by
  letI := Fintype.ofFinite I
  let y := fun i => (a i : ℂ)
  have hne : Φ (markedSample r U y) ≠ 0 := by
    rw [read]
    exact mul_ne_zero (pow_ne_zero _ hU) ha
  let b := D+1
  obtain ⟨d,hd⟩ := polyGrowth p (aeval y p) b
  obtain ⟨s,hs⟩ := marked_scale_bounds n e ‖fun i j => U i j‖ ‖v‖ ‖z‖ ‖U.det‖ b r (Fintype.card (Col I J))
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1
    ((eventually_anchor_bounds Φ (markedSample r U y) hne).and (hd.and hs))
  let B := b + d + s + 1
  have bound : ∀ᶠ l : ℕ in atTop, ∀ t, ‖(a t : ℂ)‖ ≤ (l : ℝ) := by
    apply eventually_all.mpr
    intro t
    obtain ⟨q,hq⟩ := exists_nat_gt ‖(a t : ℂ)‖
    filter_upwards [eventually_ge_atTop q] with l hl
    exact hq.le.trans (by exact_mod_cast hl)
  filter_upwards [eventually_ge_atTop (32 + L₀ + B), bound,
    stage_small (Fintype.card (Fin (2*r) → Col I J))] with l hl hb hsmall
  intro H ε j prev W stable k hlk hk L hL
  let w := markNormalized fst snd e n U v z 0 0
  have hδ : 0 ≤ ((2:ℝ)^(2*l^5))⁻¹ := by positivity
  obtain ⟨rows,T,E,A,R,hker,he,hE,hdet,hR,hadj,hres,hbound⟩ :=
    stage_pivot _ _ H ε j (2^(l^4)) _ (pure_stage_hs (2*r) w)
      (pure_stage_hb (2*r) w _ _ _ _ (by exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2:ℕ)) _))
        (fun i hi => (prev i hi).1)) hδ (fun i hi => (prev i hi).2)
  have herr := hbound.trans (hsmall _ _ le_rfl hδ le_rfl)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk2 := one_le_pow₀ hk1 (n := B)
  obtain ⟨anc,rat,C,hC,he',hin,cu,cc,scale⟩ := hL₀ k (by omega)
  obtain ⟨hφ,hy,hm⟩ := anc B (by unfold B; omega)
  obtain ⟨hsm,hprec⟩ := level_accuracy (show 32 ≤ l by omega) hlk hk
    (show B ≤ l by omega) hk2 le_rfl (by positivity) herr
  have node (i : Option (MarkParam I J → Fin L)) (t : MarkIndex I J) :
      ‖projectMarks (fullPoint a i) t‖ ≤ (k:ℝ)^b := by
    cases i with
    | none =>
      refine (hb t).trans ?_
      exact_mod_cast hlk.trans (show k ≤ k^b by
        simpa using pow_le_pow_right₀ (show 1 ≤ k by omega) (show 1 ≤ b by unfold b; omega))
    | some i =>
      change ‖((i (.inl t)).val : ℂ)‖ ≤ (k:ℝ)^b
      rw [Complex.norm_natCast]
      exact_mod_cast (i (.inl t)).isLt.le.trans
        (hL.trans (pow_le_pow_right₀ (show 1 ≤ k by omega) (Nat.le_succ D)))
  refine pivot_near r fst snd e n U v z hn hU p a Φ ha read L W stable T E A R _ _ _
    hker he hE hdet hR hadj hres hk2 ?_ ?_ hφ hy hm ?_
    ‖fun i j => U i j‖ ‖v‖ ‖z‖ ((k:ℝ)^b) C (norm_nonneg _) ?_ node (norm_le_pi_norm v)
    (norm_le_pi_norm z) hC he' hin cu cc ?_
  · simpa using hsm
  · simpa using hprec
  · exact fun i => (rat _ (node i)).trans (pow_le_pow_right₀ hk1 (by unfold B; omega))
  · exact fun i j => (norm_le_pi_norm (U i) j).trans (norm_le_pi_norm (fun i j => U i j) i)
  · exact scale.trans (pow_le_pow_right₀ hk1 (by unfold B; omega))


noncomputable def stageCutoff
    (r : ℕ) (fst snd : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hn : n ≠ 0) (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) :
    ℕ :=
  (eventually_atTop.1 (stage_near r fst snd e n U v z hn hU p a Φ ha read D)).choose

end Q484.HeightGrid
