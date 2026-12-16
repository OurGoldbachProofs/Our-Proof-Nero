import Q484.CompareFull.ImageGrid
import Q484.CompareFull.ReceiveWeight
import Q484.CompareFull.ReceivePlaces
import Q484.CompareFull.ReceiveDegree
import Q484.CompareFull.ReceivePoint
import Q484.CompareFull.ReceiveScale
import Q484.CompareFull.ReceiveJoint
namespace Q484.CompareFull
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
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
def ReceiveGrid (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    (M : ℕ → ℕ) (D : ℕ → ℕ) (k d p e₁ power : ℕ) [Fact p.Prime] (E₀ K₀ C₀ accuracy : ℝ)
    (Vars : Type) [Fintype Vars] [DecidableEq Vars]
    (origin : (Fin k → Fin d) → L) (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (gridPower : ℕ) (b₀ cGrid : ℝ) (a : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)) (tangent : Matrix (Fin d) (Fin d) ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀^k)))
    {E : Type} [Field E] (ι : L →+* E) (Γ : Vars → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})] : Prop :=
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let slots := k*(⌈X m^3⌉₊*d)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1),
    let h₀ := fun i => algebraMap L K (origin i)
    ∀ (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T)))
    (hjoint : jointEnvelope (K := K) (fun z => ∃ r w i j, left r w i j = z)
      ((m:ℝ)*R^u*Real.log 2))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let scale := (m:ℝ)*(D i₀:ℝ)^(2*exponent d k)
    let sz := ⌊scale*R^cGrid⌋₊+1
    let places := primesOverFinset v₀ (𝓞 K)
    let Kv := receiveField K p v₀
    let embed := fun v => algebraMap K (receiveField K p v₀ v)
    ∀ (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (fw : Q484.Local.complexBallApproximation K)
    (ρ : ∀ v, E →+* Kv v)
    (hcompat : ∀ v x, ρ v (ι x) = embed v (algebraMap L K x))
    (poly : Ideal (𝓞 K) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (hpoly : jointEnvelope (K := K) (fun z => ∃ v ∈ places, ∃ r w i j d,
      (poly v r w i j).coeff d = z) (scale*R^b₀*Real.log 2))
    (harch : ∀ v ∈ places, ∀ (τ : K →+* ℂ) r w i j d,
      ‖τ ((poly v r w i j).coeff d)‖ ≤ (2:ℝ)^(scale*R^b₀))
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hgrid : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^gridPower)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (degree : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u))
    (he : ∀ v r w a b, ‖embed v (left r w a b) -
      MvPolynomial.eval (fun x => ρ v (Γ x)) (MvPolynomial.map (embed v) (poly v.val r w a b))‖ ≤
      (2:ℝ)^(-30*scale)),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
    let left₁ := fun v (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
    ∀ (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => grid v a (i a)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
        let y := sampleDirection tensor x U
        LocalModel (D i₀) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), False

theorem receiveGrid_of_image {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ] (imag : L) (himag : imag^2 = -1)
    {ηWeight : ℝ} (hηWeight : 0 < ηWeight)
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    {origin : (Fin k → Fin d) → L} (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (gridPower : ℕ) {b₀ z : ℝ} (hb₀ : 43 ≤ b₀) (hz : b₀+5 ≤ z)
    {E : Type} [Field E] (ι : L →+* E) (Γ : Vars → E)
    (hΓ : ∀ j, MvPolynomial.eval₂Hom ι Γ (tensor j) = ι (origin j))
    {p : ℕ} [Fact p.Prime] (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    ∀ᶠ j in atTop, ∀ {e₁ power : ℕ} {E₀ K₀ C₀ accuracy cGrid : ℝ} {a : ℕ} {u T A C : ℝ}
      {matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)} {tangent : Matrix (Fin d) (Fin d) ℂ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k))},
      ImageGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S →
      ReceiveGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ := by
  have ha : 0 < exponent d k := by
    have hk' : 0 < k := by omega
    unfold exponent
    positivity
  have hd : Tendsto (fun i => (D i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp scale.D_top
  have hL : 0 < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  filter_upwards [receiveWeight L imag himag scale.m_top hηWeight, receiveDegree scale hk hdim tensor hb₀,
      receiveScale scale hk hdim gridPower (Fintype.card Vars) hb₀ hz,
      scale.m_top.eventually (eventually_ge_atTop 1),
      (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
      ((tendsto_rpow_neg_atTop ha).comp hd).eventually (gt_mem_nhds (one_div_pos.mpr hL))]
    with j weight deg size hm hr hw
  intro e₁ power E₀ K₀ C₀ accuracy cGrid a u T A C matrix tangent S image
  unfold ReceiveGrid
  intro m N β R J₀ slots nz nb G K _ _ _ _ _ _ _
    σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft hjoint hsize P sz places Kv embed hfield fw ρ hcompat
    poly hpoly harch grid hgrid hinj degree hZ he tens h₁ left₁ node
  obtain ⟨den,hne,hlog,hden⟩ := receiveLeft left _ ((m:ℝ)*R^u) le_rfl hjoint
  obtain ⟨hnePlaces,hs,hn0,hover,hweight⟩ := receivePlaces K p v₀
  obtain ⟨reps,hmem,hbase,hsep,hcard⟩ := weight K
  obtain ⟨n,htensor,hbudget⟩ := deg K
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hr' : 1 ≤ R := hr
  have hcost : P*R^b₀*Real.log 2 ≤ P*R^(z-1)*Real.log 2 := by
    have hP : 0 ≤ P := by unfold P; positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr' (by linarith)) hP) (Real.log_nonneg (by norm_num))
  let d₁ := ⌊P*R^b₀⌋₊
  have samples := receiveSample (m := m) (gridPower := gridPower) places poly d₁ _ _
    ((2:ℝ)^(P*R^b₀)) hcost (one_le_pow₀ hm') (by positivity) (size d₁ le_rfl)
    hpoly degree harch grid hgrid
  have hint (v : ↥places) (x : 𝓞 K) : ‖embed v (algebraMap (𝓞 K) K x)‖ ≤ 1 :=
    (receive_localRing K p v₀ v _).mpr (nodeRing_mem K v.val x)
  have hdegree : (d₁:ℝ) ≤ P*R^b₀ := Nat.floor_le (by
    have hr₀ : 0 < R := zero_lt_one.trans_le hr'
    unfold P
    positivity)
  refine image σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM hsampled ζ hζ hroot
    hB hB' hU hV left hbad hleft den hne hlog hden hsize d₁ hfield fw places hnePlaces hs
    Kv embed (receive_dense K p v₀) (vPrime (F := K) (NeZero.ne v₀)) (fun _ => rfl)
    (receive_compatible K p v₀) hn0 hover (receive_norm K p v₀) hint (receive_unit K p v₀)
    (1 / (Module.finrank ℚ L : ℝ)) hw.le hweight (fun _ _ => reps) (fun _ _ _ => hsep)
    (fun _ _ _ => hcard) poly n htensor hbudget grid hgrid hinj hdegree degree
    (fun v x => ρ v (Γ x)) hZ he (receivePointEval₂ ι Γ origin tensor hΓ embed ρ hcompat) samples ?_
  intro v hv i φ hφ
  refine ⟨hbase φ hφ, ?_⟩
  obtain ⟨ψ,rfl⟩ := (hmem φ).mp hφ
  obtain ⟨g,localize⟩ := node v hv i ψ
  refine ⟨g,?_⟩
  have heq : ∀ x : L, ψ.restrictScalars ℚ (algebraMap L K x) = algebraMap L ℂ x :=
    fun x => ψ.commutes x
  simp only [weightedSampleDirection, heq]
  exact localize

#print axioms receiveGrid_of_image
end Q484.CompareFull
