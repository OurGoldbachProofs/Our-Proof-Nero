import Q484.Compression.PhysicalWordDimensionData
import Q484.Stopping.NodeCoordinates
import Q484.Stopping.NodeFloor

namespace Q484.Criterion
open Q484.Tensor Q484.Spectral Q484.Smooth Q484.Scales Q484.Stopping Real Filter
set_option maxRecDepth 8192
set_option maxHeartbeats 480000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option diagnostics true
set_option exponentiation.threshold 1100

private theorem ceil_cost_log (T : ℝ) : 0 < ⌈exp T⌉₊ ∧ T ≤ log ⌈exp T⌉₊ := by
  have hr : 0 < ⌈exp T⌉₊ := Nat.ceil_pos.mpr (exp_pos T)
  exact ⟨hr, (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hr : (0:ℝ) < ⌈exp T⌉₊)).mpr (Nat.le_ceil (exp T))⟩

private theorem physical_card_cap (Core : Type) [Fintype Core] {a r width U : ℕ}
    (h : a*r*Fintype.card Core+width ≤ 2^(2*U)) :
    Fintype.card (Fin (Fintype.card (Fin a)) × (Fin r × Core)) +
      Fintype.card (Fin width) ≤ 2^(2*U) := by
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_assoc] using h

private theorem dimensions_of_naturals (I Core : Type) [Fintype I] [Fintype Core]
    (total N s U : ℕ) [NeZero N] (y : ℝ) (hu₀ : 40 ≤ U)
    (hs : 0 < total*s) (hn : total*s+1 ≤ U) (hwave : (waveIndices y).card ≤ 2^U)
    (floor : ∀ n : ℕ, n ≤ U → 2^s*n*2*U^300 ≤ 2^s*(N/2^s)) :
    let V := U*((waveIndices y).card+1)
    let H := Fintype.card Core
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log U
    ∀ r : ℕ, 0 < r → T ≤ log r →
    0 < Fintype.card I → Fintype.card I ≤ 2^(U/2) →
    Fintype.card I = N^total*H → r*V^1000 ≤ N^total →
    PhysicalWordSizes r I Core total N s U y := by
  intro V H D T r hr hl hx hx₀ hcard hvol
  have hu₁ : 1 ≤ U := le_trans (by decide : 1 ≤ 40) hu₀
  have hu₂ : 2 ≤ U := le_trans (by decide : 2 ≤ 40) hu₀
  have hu₃ : U/2 ≤ 2*U := (Nat.div_le_self U 2).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hspos : 0 < s := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hs; exact lt_irrefl _ hs)
  have htU := (Nat.le_mul_of_pos_right total hspos).trans (Nat.le_of_succ_le hn)
  have hq : 0 < N/2^s := by
    have h := floor 1 hu₁
    change 2^s*1*2*U^300 ≤ 2^s*(N/2^s) at h
    exact Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at h; exact (not_lt.mpr h) (by positivity))
  have hH : 0 < H := Nat.pos_of_ne_zero (fun e => by rw [hcard,e,mul_zero] at hx; exact lt_irrefl _ hx)
  have hD : 0 < D := by
    simp only [D, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact Nat.mul_pos hH (pow_pos hq _)
  have hp : 0 < N := NeZero.pos _
  have hsize : H*N^total ≤ 2^(U/2) := by rw [Nat.mul_comm, ← hcard]; exact hx₀
  have hI := hx₀.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.div_le_self U 2))
  have hcore := ((Nat.le_mul_of_pos_right H (pow_pos hp _)).trans hsize).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu₃)
  have hv : U ≤ V := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have data : Fin D ≃ sliceData H total N s := (Fintype.equivFin _).symm
  obtain ⟨_,hcap,hc,hh,hcl,_,hdim,hgap,hrep,hwidth,hcard₀,haux,hrank⟩ :=
    physical_uniform Core data hD hu₂ hv hr hH hcard rfl hx₀ hvol
      (floor total htU) hl hn
  exact ⟨Fintype.card_pos_iff.mp hD,hu₀,hs,hsize,hn,hI,hwave,_,_,_,_,hcore,
    physical_card_cap Core hcap,hrep,hwidth,hc,hh,hcl,hdim,hgap,hcard₀,haux,hrank⟩

theorem physical_word_dimensions {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ j in atTop,
    let m := seq j
    let U := auxU k m
    let y := gridY m
    let V := U*((waveIndices y).card+1)
    let N := m^k
    let s := gridS k m
    ∀ [NeZero N] (I Core : Type) [Fintype I] [Fintype Core] (total : ℕ),
    let H := Fintype.card Core
    let D := Fintype.card (sliceData H total N s)
    let T := log D + log H + 1 + 7*log 2 + 600*log U
    let r := ⌈exp T⌉₊
    total = d^k*⌈(X m)^3⌉₊^k → 0 < Fintype.card I → Fintype.card I ≤ 2^(U/2) →
    Fintype.card I = N^total*H → r*V^1000 ≤ N^total →
    PhysicalWordDimensions I Core total N s U y := by
  have hk' : 0 < k := by omega
  have hb : 0 < d^k := pow_pos hd _
  filter_upwards [node_coordinates scale hk' hb (a := 1) (C := 1) (E := 1) (T₀ := 3)
    zero_lt_one le_rfl (by norm_num) le_rfl, node_floor scale hk',
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 40)] with j coords floor hu
  intro m U y V N s nz I Core _ _ total H D T r ht hx hx₀ hcard hvol
  have hu₀ : 40 ≤ U := hu
  obtain ⟨_,_,hwave,_,hn,hs,_⟩ := coords
  change d^k*⌈(X m)^3⌉₊^k*s+1 ≤ U at hn
  change 0 < d^k*⌈(X m)^3⌉₊^k*s at hs
  rw [← ht] at hn hs
  obtain ⟨hr,hl⟩ := ceil_cost_log T
  exact dimensions_of_naturals I Core total N s U y hu₀ hs hn hwave floor r hr hl hx hx₀ hcard hvol

end Q484.Criterion




