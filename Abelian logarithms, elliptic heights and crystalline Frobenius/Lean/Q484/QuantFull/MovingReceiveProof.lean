import Q484.QuantFull.MovingReceive
import Q484.QuantFull.ThetaReceiveBounds
import Q484.CompareFull.ReceiveGrid
namespace Q484.QuantTheta
open Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

theorem movingReceive_of_poly (seq : QuantitativeInput r t E x₀) {M D : ℕ → ℕ}
    (scale : PaperScale M D) {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d)
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] (ιe : Fin d ≃ Letter ι)
    (bound : ℕ) {b₀ z : ℝ} (hb₀ : 43 ≤ b₀) (hz : b₀+5 ≤ z)
    {p : ℕ} [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    let k := Fintype.card ι * r
    ∀ᶠ j in atTop, ∀ {e₁ power : ℕ} {E₀ K₀ C₀ accuracy cGrid : ℝ} {a : ℕ} {u T A C : ℝ}
      {test : AddSubgroup ((Fin k → Fin d) → ZMod (M j ^ k)) → ((Fin k → Fin d) → ℂ) → Prop}
      (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
      (point : ∀ v, ι → receiveField K p v₀ v) (lift : ∀ v, receiveField K p v₀ v →+* L₀)
      (_isom : ∀ v x, ‖lift v x‖ = ‖x‖) (_hp : ∀ v i, lift v (point v i) = x₀ i)
      (_hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M j:ℝ)^e₁)
      (_fw : Q484.Local.complexBallApproximation K),
      MovingPoly seq L M (fun i => (D i:ℝ)) d p e₁ power ιe E₀ z K₀ C₀ accuracy bound b₀ cGrid a u T A C j test →
      MovingReceive seq L M D d p e₁ power ιe E₀ z K₀ C₀ accuracy bound b₀ cGrid a u T A C j K v₀ point test := by
  intro k
  have ha : 0 < exponent d k := by
    have hk' : 0 < k := by unfold k; omega
    unfold exponent
    positivity
  have hd : Tendsto (fun i => (D i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp scale.D_top
  have hL : 0 < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [Q484.QuantTheta.receiveDegree seq.ht scale hk hdim (gridJetDegree ι r) hb₀,
      Q484.QuantTheta.receiveScale seq.ht scale hk hdim bound (Fintype.card ι) hb₀ hz,
      scale.m_top.eventually (eventually_ge_atTop 1),
      (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
      ((tendsto_rpow_neg_atTop ha).comp hd).eventually (gt_mem_nhds (one_div_pos.mpr hL))]
    with j deg size hm hr hw
  intro e₁ power E₀ K₀ C₀ accuracy cGrid a u T A C test K _ _ _ _ point lift isom hp hfield fw image
  unfold MovingReceive
  intro k' m N β R J₀ slots nz nb G _ _ _ σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀
    hsampled ζ hζ hroot B hB hB' hU hV left bad hbad hleft hjoint hsize P radius sz places embed
    poly hpoly harch grid hinj hgrid degree hZ he tensor tens h₁ left₁ node
  obtain ⟨den,hne,hlog,hden⟩ := receiveLeft left _ ((m:ℝ)*R^u) le_rfl hjoint
  obtain ⟨hnePlaces,hs,hn0,hover,hweight⟩ := receivePlaces K p v₀
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hr' : 1 ≤ R := hr
  have hcost : P*R^b₀*Real.log 2 ≤ P*R^(z-1)*Real.log 2 := by
    have hP : 0 ≤ P := by unfold P; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr' (by linarith)) hP) (Real.log_nonneg (by norm_num))
  let d₁ := ⌊P*R^b₀⌋₊
  have samples := receiveSample (m := m) (gridPower := bound) places poly d₁ _ _
    ((2:ℝ)^(P*R^b₀)) hcost (one_le_pow₀ hm') (by positivity) (size d₁ le_rfl)
    hpoly degree harch grid hgrid
  have hint (v : ↥places) (x : 𝓞 K) : ‖embed v (algebraMap (𝓞 K) K x)‖ ≤ 1 :=
    (receive_localRing K p v₀ v _).mpr (nodeRing_mem K v.val x)
  have hdegree : (d₁:ℝ) ≤ P*R^b₀ := Nat.floor_le (by
    have hr₀ : 0 < R := zero_lt_one.trans_le hr'
    unfold P
    positivity)
  exact image σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM hsampled ζ hζ hroot
    hB hB' hU hV left hbad hleft den hne hlog hden hsize d₁ hfield fw places hnePlaces hs
    (receiveField K p v₀) embed (receive_dense K p v₀) (vPrime (F := K) (NeZero.ne v₀)) (fun _ => rfl)
    (receive_compatible K p v₀) hn0 hover (receive_norm K p v₀) hint (receive_unit K p v₀)
    (1 / (Module.finrank ℚ L : ℝ)) hw.le hweight poly deg grid hinj hgrid hdegree degree
    point lift isom hp hZ he samples node

#print axioms movingReceive_of_poly
end Q484.QuantTheta

