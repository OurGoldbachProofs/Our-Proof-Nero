import Q484.ReceivingFull.Ready
import Q484.ReceivingFull.GridAux
import Q484.ReceivingFull.GridScale
import Q484.ReceivingFull.HeightScaleEventual
import Q484.ReceivingFull.SelectScale

namespace Q484.ReceivingFull
open Filter Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout
open scoped Classical

set_option maxHeartbeats 1700000
set_option pp.maxSteps 120

theorem eventually_ready {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a z b : ℝ} (ha : 0 < a) (hz : 64 ≤ z) (J : Type) [Fintype J]
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ b)
    (B H₀ G radius δ Hw E : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let t := ⌈R^31⌉₊^2
    let order := m i * ⌈R⌉₊^(k+65)
    ∀ [NeZero (m i^k)] (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m i:ℝ)^e₁ →
    ∀ (bits deg : ℕ) (Hq Hpoint : ℝ),
      (bits:ℝ) ≤ P → (order:ℝ) ≤ P → (deg:ℝ) ≤ P → Hq ≤ P → Hpoint ≤ R^z →
      Ready F J n (m i^k) l p g t height c (m i) order deg b₀ ⌊R^20⌋₊ bits
        H₀ G radius δ Hq Hw Hpoint ((m i:ℝ)*R^E) P (P*R^b) := by
  let Z := ((g:ℝ)+5)*z
  have hz₁ : 1 ≤ z := by linarith only [hz]
  have hz₀ := zero_le_one.trans hz₁
  have hZ : 3*z+1 ≤ Z := by
    unfold Z
    linarith only [hz₁,mul_nonneg (Nat.cast_nonneg g (α := ℝ)) hz₀]
  have hZ₀ : 0 ≤ Z := by linarith only [hZ,hz₁]
  have large (u : ℝ) : ∀ᶠ i in atTop, u ≤ smoothR (m i)^z := by
    have top := smooth_top.comp scale.m_top
    filter_upwards [top.eventually (eventually_ge_atTop 1),
      top.eventually (eventually_ge_atTop u)] with i hr hu
    exact hu.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hr hz₁)
  filter_upwards [final_scale scale ha.le hZ₀ hb, gridAux scale k hz,
    gridPrecision scale E ha, scale.m_top.eventually (gridScale k n l c p e₁ B),
    height_scale scale J n l b₀ Hw a z hz₁, large H₀,large G,large height,
    large (Fintype.card (Option (Fin n))),large (6*discCutoffCost radius δ)]
    with i hfin haux hsize hgrid hheight hh hg he hc hcut
  intro R P t order inst F _ _ hf bits deg Hq Hpoint hbits hord hdeg hq hpoint
  obtain ⟨hp,hm,hx,hs⟩ := hfin
  obtain ⟨hr,hl,ht,hn⟩ := haux
  obtain ⟨hcost,hfac,hc',hy,hcard,hprime,hball⟩ := hgrid F hf
  have hr₁ : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 100) hr
  have hr₀ := zero_le_one.trans hr₁
  have hp₀ : 0 ≤ P := zero_le_one.trans hp
  have hY : 100 ≤ R^z := le_trans hr (by simpa using Real.rpow_le_rpow_of_exponent_le hr₁ hz₁)
  have hYX : R^z ≤ R^Z := Real.rpow_le_rpow_of_exponent_le hr₁ (by linarith only [hZ,hz₁])
  have hPY : P ≤ P*R^z := le_mul_of_one_le_right hp₀ (Real.one_le_rpow hr₁ hz₀)
  have hPX := mul_le_mul_of_nonneg_left hYX hp₀
  have hPX' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hZ) hp₀
  have hN : 0 ≤ Real.log ((m i^k:ℕ):ℝ) := Real.log_nonneg
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m i^k)))
  have hsel := selection_terms g t hY ht hh hg hc (Nat.cast_nonneg _) he hl hN hpoint
  have heq : (R^z)^(g+5) = R^Z := by
    rw [show Z = z*((g+5:ℕ):ℝ) by unfold Z; push_cast; ring, Real.rpow_mul_natCast hr₀]
  rw [heq] at hsel
  obtain ⟨hsmall,hrecv,hcost'⟩ := disc_small hδ hd1 hp hcut hbits hdeg hord
  obtain ⟨hH,hd,hL⟩ := hheight _ order deg Hq hsmall (hord.trans hPY) (hdeg.trans hPY) (hq.trans hPY)
  have hmX := hm.trans (hPY.trans hPX)
  obtain ⟨hS,hM,hbi,hTot,ha',hrec⟩ := scale_absorb hp hx hs (hH.trans hPX') (hL.trans hPX')
    (hd.trans hPX') (Nat.cast_nonneg _) (ht.trans hYX) (Nat.cast_nonneg _)
    hsel.1 hsel.2.1 hsel.2.2 (hball.trans hmX) (hrecv.trans hPX) (hfac.trans hmX)
  have hpM := (hPY.trans hPX).trans hM
  have hmM := hm.trans hpM
  have hMS : P*R^b/1000 ≤ P*R^b := by linarith only [hS]
  exact ⟨hp₀, by positivity, hn,hcost,hS,hbi,hTot,hfac.trans hmM,hmM,ha',
    hc'.trans hmM,hy.trans hmM,hcard.trans hmM,hsize.trans hpM,hrec,hpM,
    hprime.trans hmM,hball.trans hmM,((hcost'.trans hPX).trans hM).trans hMS⟩

#print axioms eventually_ready
end Q484.ReceivingFull
