import Q484.CompareFull.ReceiveGrid
import Q484.CompareFull.ReceiveLiftScale
import Q484.MixedFull.LiftFamily
import Q484.Division.ReceivePadic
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
open Q484.Mixed
def LiftGrid (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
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
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hgrid : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^gridPower)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hZ : ∀ v r w a b, ‖embed v (left r w a b)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := JetIndex d J₀ × G
    let Ω := (Fin k × β) × BoundedFrequency d m
    let limit := scale*R^(b₀-1)
    let point := fun v x => ρ v (Γ x)
    ∀ (perm : Ideal (𝓞 K) → Equiv.Perm I) (raw : Ω → Matrix I I (MvPolynomial Vars K))
    (Z : Ω → Matrix I I K) (proj trim : Matrix I I K)
    (hproj : ∀ r w, left r w = Z (r,w) * proj)
    (original : ∀ v, Ω → Matrix I I (Kv v)) (deleted : ℕ) (H cost : ℝ)
    (hH : 0 ≤ H) (hlim : H ≤ limit) (hcost : cost ≤ limit)
    (hd : ∀ u i j, (raw u i j).totalDegree ≤ ⌊scale*R^b₀⌋₊)
    (hu : ∀ v u, ((Z u).map (embed v) - original v u).rank ≤ deleted)
    (hnorm : ∀ v u i j, ‖embed v ((Z u * proj) i j)‖ ≤ (2:ℝ)^H)
    (arch : ∀ u (σ : K →+* ℂ) i j d,
      ‖σ (((raw u * trim.map MvPolynomial.C : Matrix I I (MvPolynomial Vars K)) i j).coeff d)‖ ≤ (2:ℝ)^limit),
    let sample := fun (v : ↥places) u => ((waveShear (perm v.val) (raw u)).map
      (MvPolynomial.map (embed v))).map (MvPolynomial.eval (point v))
    let corrected := fun s : ↥places × Ω =>
      waveShear (perm s.1.val) (raw s.2) * (waveShear (perm s.1.val) trim).map MvPolynomial.C
    ∀ (ht : ∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale))
    (hc : ∀ v u i j, ‖(sample v u * (waveShear (perm v.val) trim).map (embed v)) i j‖ ≤ (2:ℝ)^H)
    (hcorrect : jointEnvelope (K := K) (fun z => ∃ s i j d, (corrected s i j).coeff d = z) cost)
    (node : ∀ (lift : Ideal (𝓞 K) → Ω → Matrix I I K),
    let poly := fun v r w => rightGrid (perm v) (raw (r,w)) trim (lift v (r,w))
    ∀ (hrank : ∀ v ∈ places, ∀ (u : Ω) (x : Vars → K) (σ : K →+* ℂ),
      (((poly v u.1 u.2).map (MvPolynomial.eval x)).map σ -
        ((waveShear (perm v) (raw u)).map (MvPolynomial.eval x)).map σ).rank ≤
        deleted + (1 - proj).rank + 2 * (1 - trim).rank),
    let tens := fun j => MvPolynomial.map (algebraMap L K) (tensor j)
    let h₁ := fun v (i : Vars → Fin sz) j => MvPolynomial.eval (fun a => (grid v a (i a) : K)) (tens j)
    let left₁ := fun v (i : Vars → Fin sz) r w =>
      (poly v r w).map (MvPolynomial.eval (fun a => (grid v a (i a) : K)))
    ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[L] ℂ),
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ),
        let x := fun a => grid v a (i a)
        let U := fun _ : Fin k =>
          (tangent * matrix.map (MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ))))ᵀ
        let y := sampleDirection tensor x U
        LocalModel (D i₀) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i)), False

theorem liftGrid_of_receive {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {Vars : Type} [Fintype Vars] [DecidableEq Vars]
    {origin : (Fin k → Fin d) → L} {tensor : (Fin k → Fin d) → MvPolynomial Vars L}
    {gridPower : ℕ} {b₀ : ℝ} (hb₀ : 43 ≤ b₀) (e₁ : ℕ)
    {E : Type} [Field E] {ι : L →+* E} {Γ : Vars → E}
    {p : ℕ} [Fact p.Prime] {v₀ : Ideal (𝓞 L)} [v₀.IsMaximal]
    [v₀.LiesOver (Ideal.span {(p : ℤ)})] :
    ∀ᶠ j in atTop, ∀ {power : ℕ} {E₀ K₀ C₀ accuracy cGrid : ℝ} {a : ℕ} {u T A C : ℝ}
      {matrix : Matrix (Fin d) (Fin d) (MvPolynomial Vars L)} {tangent : Matrix (Fin d) (Fin d) ℂ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (M j^k))},
      ReceiveGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ →
      LiftGrid L M D k d p e₁ power E₀ K₀ C₀ accuracy Vars origin tensor gridPower b₀ cGrid a u T A C j matrix tangent S ι Γ v₀ := by
  filter_upwards [receiveLiftScale scale hk hdim e₁ p hb₀,
    scale.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp scale.m_top).eventually (eventually_gt_atTop 0)] with j bounds hm hr
  intro power E₀ K₀ C₀ accuracy cGrid a u T A C matrix tangent S recv
  unfold LiftGrid
  intro m N β R J₀ slots nz nb G K _ _ _ _ _ _ _
    σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft hjoint hsize P sz places Kv embed hfield fw ρ hcompat
    grid hgrid hinj hZ I Ω limit point perm raw Z proj trim hproj original deleted H cost hH hlim hcost
    hd hu hnorm arch sample corrected ht hc hcorrect node
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < smoothR m := hr
  have hJ : 0 < J₀ := Nat.ceil_pos.mpr (by positivity : 0 < (m:ℝ)*smoothR m^40)
  let _ : Nonempty (JetIndex d J₀) := ⟨⟨fun _ => 0, by simpa [jetDegree] using hJ⟩⟩
  have hP0 : 0 ≤ P := by unfold P; positivity
  obtain ⟨hL, hthr, hi, hP, hb⟩ := bounds q hq K hfield
  obtain ⟨lift,hl,hj,deg,he,rank⟩ := liftFamily p places Kv embed point
    (vPrime (F := K) (NeZero.ne v₀)) (receive_compatible K p v₀) (receive_dense K p v₀)
    fw perm raw Z proj trim original deleted ⌊P*R^b₀⌋₊ H P cost hH hP0 hd hu hnorm ht hc hcorrect
  obtain ⟨hpoly,harch⟩ := receiveLift (Fact.out : p.Prime).one_lt hL hlim hthr hi hP hcost hb
    places perm raw trim lift arch hl hj
  let poly := fun v r w => rightGrid (perm v) (raw (r,w)) trim (lift v (r,w))
  refine recv σ₀ hindex q hq χ hχ hqmul hχmul idx U V hDM hsampled ζ hζ hroot
    hB hB' hU hV left hbad hleft hjoint hsize hfield fw ρ hcompat poly hpoly harch
    grid hgrid hinj (fun v hv r w => deg v hv (r,w)) hZ ?_ (node lift rank)
  intro v r w i l
  rw [hproj]
  exact (he v (r,w) i l).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
#print axioms liftGrid_of_receive
end Q484.CompareFull
