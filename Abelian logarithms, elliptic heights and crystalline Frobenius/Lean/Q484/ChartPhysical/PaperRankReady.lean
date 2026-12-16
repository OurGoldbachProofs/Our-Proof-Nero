import Q484.ChartPhysical.PaperRankScale
namespace Q484.ChartPhysical
open Q484.ReceivingFull
open Filter Q484.Scales Q484.Local Q484.Division Q484.Smooth Q484.Readout
open scoped Classical

set_option maxHeartbeats 1700000
set_option pp.maxSteps 120

theorem paper_eventually_ready {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a z b : ℝ} (ha : 0 < a) (hz : 64 ≤ z) (J : Type) [Fintype J]
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ b)
    (B H₀ G radius δ Hw E : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let t := ⌈R^31⌉₊^2
    let order := jetOrder (m i)
    ∀ [NeZero (m i^k)] (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m i:ℝ)^e₁ →
    ∀ (bits deg : ℕ) (Hq Hpoint : ℝ),
      (bits:ℝ) ≤ P → (order:ℝ) ≤ P → (deg:ℝ) ≤ P → Hq ≤ P → Hpoint ≤ R^z →
      Ready F J n (m i^k) l p g t height c (m i) order deg b₀ ⌊R^31⌋₊ bits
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
  obtain ⟨hr,hl,ht,_⟩ := haux
  obtain ⟨hcost,hfac,hc',hy,hcardLarge,hprime,hball⟩ := hgrid F hf
  have hr₁ : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 100) hr
  have hr₀ := zero_le_one.trans hr₁
  have hcard : Real.log (Fintype.card (JetIndex l order × FullGrid (Fin n) (m i^k)):ℝ) ≤ m i := by
    rcases paper_card_mono (paper_order_le (m i) k) l (FullGrid (Fin n) (m i^k)) with h | h
    · exact h.trans hcardLarge
    · change Fintype.card (JetIndex l order × FullGrid (Fin n) (m i^k)) = 0 at h
      rw [h, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
  have hn : ⌊R^31⌋₊^2 ≤ t := by
    have hle : ⌊R^31⌋₊ ≤ ⌈R^31⌉₊ := by
      exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ R^31)).trans (Nat.le_ceil (R^31))
    exact Nat.pow_le_pow_left hle 2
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

#print axioms paper_eventually_ready
open MvPolynomial

theorem paper_receiving_scales {m D : ℕ → ℕ} (scale : PaperScale m D)
    {a z b : ℝ} (ha : 0 < a) (hz : 64 ≤ z) (J : Type) [Fintype J]
    (k n l p g height c b₀ e₁ : ℕ) (hb : 3*(((g:ℝ)+5)*z)+1 ≤ b)
    (B H₀ G radius δ Hw E : ℝ) (hδ : 0 < δ) (hd1 : δ ≤ 1)
    (d₀ d w e : ℕ) (hd₀ : k+75 ≤ d₀) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let P := precision a (m i) (D i)
    let t := ⌈R^31⌉₊^2
    let order := jetOrder (m i)
    let M := ⌈precision 0 (m i) (D i) * R^((d₀+1 : ℕ) : ℝ)⌉₊
    let deg := d*(M+1)
    let bits := deg*(Fintype.card (Unit ⊕ (Option (Fin n) × J)) + w*⌈Real.logb 2 R⌉₊)+1+M/2+1
    ∀ [NeZero (m i^k)] (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + rootDiscr F ≤ B*(m i:ℝ)^e₁ →
    ∀ (r Hpoint : ℝ), r ≤ (m i : ℝ)*R^e → Hpoint ≤ R^z →
    let Hq := (bits : ℝ)*Real.log 2 + Real.log (max 1 (Real.exp (A*M)*Real.exp r+2))
    Ready F J n (m i^k) l p g t height c (m i) order deg b₀ ⌊R^31⌋₊ bits
        H₀ G radius δ Hq Hw Hpoint ((m i:ℝ)*R^E) P (P*R^b) ∧
    ∀ {K U : Type} [Field K] [Algebra K F] [Algebra K ℂ]
      (q : U → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F), (∀ u, (q u).totalDegree ≤ deg) →
      (∀ (ψ : F →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp Hq) →
      (discCutoff bits deg order radius δ (2*P) : ℝ) ≤ P*R^d₀ ∧
      (∀ u, ((q u).totalDegree : ℝ) ≤ P*R^d₀) ∧
      ∀ (ψ : F →ₐ[K] ℂ) u, simplexMass (MvPolynomial.map ψ.toRingHom (q u)) ≤
        (2 : ℝ)^(P*R^d₀) := by
  filter_upwards [paper_eventually_ready scale ha hz J k n l p g height c b₀ e₁ hb B H₀ G radius δ Hw E hδ hd1,
    paper_tower_candidate (V := Unit ⊕ (Option (Fin n) × J)) scale ha k d₀ d w e hd₀ A radius δ hA hδ hd1]
    with i hready hcand
  intro R P t order M deg bits inst F _ _ hf r Hpoint hr hpoint Hq
  obtain ⟨hbits,horder,hdeg,hq,hall⟩ := hcand r hr
  refine ⟨hready F hf bits deg Hq Hpoint hbits horder hdeg hq hpoint, ?_⟩
  intro K U _ _ _ q hd hpA
  exact hall (K := K) q hd hpA

#print axioms paper_receiving_scales
end Q484.ChartPhysical


