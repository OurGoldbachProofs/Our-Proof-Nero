import Q484.Compression.PhysicalUniform
import Q484.Tensor.CapacityMult
import Q484.Tensor.UniformCopies
import Q484.Stopping.NodeFloor

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Q484.Scales Q484.Stopping Real Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem physical_paper_packing {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k b : ℕ} (hk : 2 ≤ k) (hb : 0 < b) (c : ℕ) :
    ∀ᶠ j in atTop,
    let m := seq j
    let full := ⌈(X m)^3⌉₊^k
    let rest := (1+⌈(X m)^3⌉₊)^k-full
    let U := auxU k m
    let V := U*((waveIndices (gridY m)).card+1)
    let N := m^k
    let total := b*full
    let s := gridS k m
    ∀ {d H t : ℕ} {W Core : Type} [Fintype W] [Fintype Core]
      (idx : ((Fin k → Fin N) × (W × JetIndex t (jetOrder m))) ≃ Fin H),
      t ≤ c*rest → Fintype.card W ≤ m^(c*rest) → 0 < H →
      (Fin d ≃ sliceData H total N s) → 0 < d →
      Fintype.card Core = H → N^total * Fintype.card Core ≤ 2^(U/2) →
      total ≤ U → total*s+1 ≤ U →
    let T := log d + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T⌉₊
    0 < r ∧ (r:ℝ) ≤ 2*exp T ∧ exp T ≤ (deg j:ℝ)^(((1/2:ℝ)/4)*full) ∧
    r*V^1000 ≤ N^total ∧
    let a := uniformActive (N^total) r V
    let steps := total*s
    let repeatFactor := packingRepeat (Fintype.card (Fin a)) U
    let rankWidth := ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊
    let stationC := logb 2 ((repeatFactor:ℝ)*Fintype.card (Fin r))
    let stationH := logb 2 ((packingBound (Fintype.card (Fin a)) repeatFactor steps:ℝ)*Fintype.card Core)
    let saving := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    a*r*Fintype.card Core ≤ 2^U ∧ a*r*Fintype.card Core+rankWidth ≤ 2^(2*U) ∧ 0 ≤ stationC ∧ 0 ≤ stationH ∧ stationC ≤ (U:ℝ) ∧
    saving = (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2 ∧
    stationC + stationH ≤ (steps:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧
    1 ≤ (steps:ℝ) - 2*stationH ∧ 0 < repeatFactor ∧
    ⌊(Fintype.card (Fin a):ℝ)*Fintype.card (Fin r)*Fintype.card Core*((U:ℝ)^500)⁻¹⌋₊ ≤ rankWidth ∧
    (Fintype.card (Fin repeatFactor × Fin r):ℝ) ≤ exp (stationC * log 2) ∧
    (Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core):ℝ) ≤
      exp (stationH * log 2) ∧
    (rankWidth:ℝ) ≤ (Fintype.card (Fin repeatFactor × Fin r):ℝ) *
      Fintype.card (Fin (packingBound (Fintype.card (Fin a)) repeatFactor steps) × Core) *
        ((U:ℝ)^500)⁻¹ := by
  have hk' : 0 < k := by omega
  filter_upwards [capacity_mult scale hk hb c (by norm_num : (0:ℝ)<1/2) (by norm_num),
    node_floor scale hk', ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (eventually_gt_atTop 0)] with j cap floor hu hm
  intro m full rest U V N total s d H t W Core _ _ idx ht hw hH data hd hcore hx htotal hsteps T r
  have hU : 2 ≤ U := hu
  have hV : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  haveI : NeZero N := ⟨pow_ne_zero _ (Nat.ne_of_gt hm)⟩
  obtain ⟨hT,hvol⟩ := cap idx ht hw hH data hd
  obtain ⟨hr,hl,hs,_⟩ := uniform_copies d H U V (N^total) (N^total) hd hH (by omega) hvol hvol
  have he : 1 ≤ exp T := by
    apply Real.one_le_exp_iff.mpr
    have hd' := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)
    have hh' := log_nonneg (show (1:ℝ) ≤ H by exact_mod_cast hH)
    have hu' := log_nonneg (show (1:ℝ) ≤ U by exact_mod_cast (show 1 ≤ U by omega))
    have h₂ := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
    unfold T
    positivity
  refine ⟨hr, ?_, hT, hs, physical_uniform Core data hd hU hV hr
    (hH.trans_eq hcore.symm) rfl hcore hx hs (floor total htotal) ?_ hsteps⟩
  · have h : (r:ℝ) < exp T + 1 := Nat.ceil_lt_add_one (exp_pos T).le
    linarith
  · rw [hcore]
    exact hl

end Q484.Criterion
