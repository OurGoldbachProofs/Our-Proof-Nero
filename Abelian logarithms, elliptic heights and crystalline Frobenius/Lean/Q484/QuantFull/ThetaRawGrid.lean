import Q484.QuantFull.ThetaRawDef
import Q484.QuantFull.ThetaConditionedGrid
namespace Q484.QuantTheta
open Q484.CompareFull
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
theorem rawGridByTest {θ : ℝ} {L : Type} [Field L] [NumberField L]
    [Algebra L ℂ]
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {p : ℕ} [Fact p.Prime] {e₁ power : ℕ} {E₀ z K₀ C₀ accuracy : ℝ}
    (a : ℕ) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 1 ≤ u) (huz : u+2 ≤ z)
    (hz : 41 ≤ z) {vcount : ℕ} {b₀ cGrid : ℝ} :
    ∀ᶠ i in atTop,
    ∀ (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    Q484.QuantTheta.ConditionedGrid θ L M D k d p e₁ power E₀ z K₀ C₀ accuracy vcount b₀ cGrid a u 46 1 T i test →
    RawGrid θ L M D k d p e₁ power E₀ z K₀ C₀ accuracy vcount b₀ cGrid a u T A C i test := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [installDimension scale hk hdim, principalInstallBudget scale hk hdim C,
    principalNorm scale hk' d A, principalBig scale k d] with i dims bud norms big test est
  unfold RawGrid
  intro m N s β R J₀ J slots P₁ full n W₀ nz nb H G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h hsampled ζ hζ hroot
    v hv B b hB hB' hb hb' hU hV c₀ hdv hall left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz Vars _ _ d₁ hfield hvars fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    replacement grid hinj hdegree degree point hZ he sampleSize tensor node
  obtain ⟨hH,hn,hcard,hwidth,hmult,⟨row⟩,⟨col⟩,⟨coord⟩,hpos,hdimeq⟩ := dims S q hindex hq
  obtain ⟨hx,hc',hn',hedge,hregs,hm',hmax,h45,h46⟩ := bud
  obtain ⟨hH',hz₁,hJ,hr',hshift,hshiftExp,hcost,hmask,hcost'⟩ := norms hB hB' hb hb'
  let f := Equiv.refl (Fin k → Fin d)
  let orb := orbitEquiv full m J (Multiplicative S)
  let active : Fin (n*s) × Bool → Fin n := gridActive
  let pick := fun t => targetGridKey f coord (active t)
  let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
  let rows := multiJointRows T₁ (Fin k × β) G d J₀
  let e := ((Equiv.refl (Subtype P)).prodCongr rows).trans
    (globalPassiveRow (targetGridLabels f S β) orb row)
  let Z := rawLetters T₁ (Subtype P) idx pick left right
  let ε := (2:ℝ)^(-((m:ℝ)*R^T))
  let Z₀ := (2:ℝ)^((m:ℝ)*R^45)
  let regs := Fintype.card (Fin k × β)
  let δ := (regs:ℝ)*ε*(Z₀+ε)^(regs-1)
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hZ₀ : 0 ≤ Z₀ := zero_le_one.trans hz₁
  have hδ : 0 ≤ δ := by unfold δ; positivity
  obtain ⟨⟨huv,hvu⟩,hP,⟨r,hrank,hsplit⟩,hexpand⟩ :=
    principalInstall U h f S coord idx σ₀.toRingHom hdim m J J₀ v hv ζ hζ q hq χ hχ V hDM
      hB hU hV hH' hr' hJ orb row col hb hdv hall hroot hn hx hc' hbad hn' hk' hedge hZ₀ hε
      (le_refl δ) hqmul hχmul hδ big hz₁ hcost hmask active left hleft
      (fun t w hw => principalShiftNorm σ₀.toRingHom J₀ χ q hq (fun a => U a.1) idx
        (activeEmbedding idx (pick t)) w hw (fun a => hU a.1) hB hH' hshift hshiftExp)
  have hdim' := hmax _ hcard
  rw [← hdimeq] at hdim'
  have upper := (hcost' _ (Nat.cast_nonneg _) hdim').trans_eq h46
  refine est W S coord (globalFullTransform U h) hsampled col e (targetGridEmbedding f coord)
    (fun _ => globalBothRest U h S) (fun t => uniformGridOffset f coord idx (active t) J₀)
    _ _ huv hvu σ₀ r regs Z₀ _ hZ₀ (hz₁.trans (le_max_left _ _)) hregs h45 upper
    Z Prod.mk hH hcard hwidth den hne hlog single (rawExpansion idx pick) hden hsize hexpand
    hmult hpos hrank hP hsplit Vars d₁ hfield hvars fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ replacement grid hinj
    hdegree degree point hZ he sampleSize tensor ?_
  intro v hv i₁ φ
  obtain ⟨g,U',localize,htest⟩ := node v hv i₁ φ
  refine ⟨g,U',?_,htest⟩
  let y := sampleDirection tensor (fun a => grid v a (i₁ a)) U'
  let Z₁ := fun a => (replacement v a).map (MvPolynomial.eval (fun b => (grid v b (i₁ b) : K)))
  exact Eq.mp (congrArg (fun Q => Q484.QuantTheta.LocalizedLetters θ (D i) E₀ (some accuracy) power K₀ C₀ Q g
    y (φ.restrictScalars ℚ).toRingHom I Z₁ H n N s) (principalRowMap S)) localize

#print axioms rawGridByTest
end Q484.QuantTheta
