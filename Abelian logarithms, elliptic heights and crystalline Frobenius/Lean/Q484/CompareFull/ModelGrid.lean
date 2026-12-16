import Q484.CompareFull.SingleBudget
import Q484.CompareFull.RawGrid
import Q484.CompareFull.InstallBudget
import Q484.CompareFull.InstallDimension
import Q484.CompareFull.PrincipalInstall
import Q484.CompareFull.PrincipalNorm
import Q484.CompareFull.PrincipalRow
import Q484.CompareFull.AlphabetLocalized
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
theorem singleBudgetScale {M D : ℕ → ℕ} (scale : PaperScale M D)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (hc₀ : 0 < c₀)
    (A u : ℝ) (hu : 45 ≤ u) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hroot : ζ ^ N = 1)
    (v : ↥(allSelections (Fin k) (β × Fin d)) → (P₁ ⊕ (Fin k → β)) → K)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hdv : ∀ i j, (c₀:K)*v i j ∈ (integralClosure ℤ K).toSubring)
    (hall : ∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Q : ℝ) (hQ : (m:ℝ) ≤ Q) (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ Q*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^(Q*R^u)),
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∃ den' : Ideal (𝓞 K), den' ≠ ⊥ ∧
      normalizedLogNorm den' ≤ Q*R^(u+1)*Real.log 2 ∧
      (∀ a i j, IdealClears den' (single a i j)) ∧
      (∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^(Q*R^(u+1))) := by
  filter_upwards [jetCost scale hk hdim hc₀, jetNorm scale hk hdim A,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2)] with i cost norm hr
  intro m N β R J₀ J P₁ full nz nb G K _ _ _ _ _ S q hq χ hχ ζ hroot v b hb hb' hdv hall
    left Q hQ den hne hlog hden hsize P T₁ right single
  have hQ₀ : 0 ≤ Q := (Nat.cast_nonneg m).trans hQ
  obtain ⟨hE,he⟩ := cost (K := K) q hq
  obtain ⟨hd,hs⟩ := jetDen χ q full J J₀ v ζ P m hχ hroot hdv hall hb
  obtain ⟨hne',heq,hd',hs'⟩ := singleDenProduct T₁ (Subtype P) left right den _ hne hE
    (by positivity : 0 ≤ (2:ℝ)^(Q*R^u)) hden hsize hd hs
  have hR : 2 ≤ R := hr
  have hR' : 1 ≤ R := by linarith
  have hR₀ : 0 < R := by linarith
  have hu' : (m:ℝ)*R^45 ≤ Q*R^u := by
    refine (mul_le_mul_of_nonneg_right hQ (pow_nonneg hR₀.le 45)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hQ₀
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hR' (by norm_num; exact hu)
  have hmul : Q*R^u + Q*R^u ≤ Q*R^(u+1) := by
    rw [Real.rpow_add hR₀, Real.rpow_one, ← mul_assoc, ← mul_two]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have ha := le_trans (le_add_of_nonneg_right (by positivity)) hmul
  refine ⟨_, hne', ?_, hd', ?_⟩
  · rw [heq]
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    exact (add_le_add hlog he).trans (by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ((add_le_add le_rfl hu').trans hmul) hl)
  · intro a τ i j
    exact (hs' a τ i j).trans (max_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) ha)
      ((norm hb hb').trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (hu'.trans ha))))


def ModelGrid (L : Type) [Field L] [NumberField L] (imag : L)
    (M : ℕ → ℕ) (D : ℕ → ℝ) (k d p e₁ power : ℕ) (E₀ z K₀ C₀ ηWeight accuracy : ℝ)
    (vcount : ℕ) (b₀ cGrid : ℝ) (a c₀ : ℕ) (u T A C : ℝ) (i₀ : ℕ)
    (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k)) → ((Fin k → Fin d) → ℂ) → Prop) : Prop :=
    let m := M i₀
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let slots := k*(⌈X m^3⌉₊*d)
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let W₀ := Fin k × β → JetIndex d J₀
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (σ₀ : K →ₐ[ℚ] ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) (hindex : S.index = m)
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hqmul : ∀ r a c, q r (a*c) = q r a + q r c)
    (hχmul : ∀ r a c, χ r (a*c) = χ r a * χ r c)
    (idx : Fin slots ≃ Fin k × β × Fin d)
    (U V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hDM : ∀ a, V a * U a = 1)
    (h₀ : (Fin k → Fin d) → K) (hsampled : sampledBounds (globalFullTransform U (fun j => σ₀ (h₀ j))) m a N S)
    (ζ : K) (hζ : σ₀ ζ = ZMod.stdAddChar (1 : ZMod N)) (hroot : ζ ^ N = 1)
    {B b : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hU : ∀ a i j, ‖U a i j‖ ≤ B) (hV : ∀ a i j, ‖V a i j‖ ≤ B)
    (hd₀ : ∀ j, (c₀:K)*h₀ j ∈ (integralClosure ℤ K).toSubring)
    (ha₀ : ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ b)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    {bad : ℕ} (hbad : (bad:ℝ) ≤ C*(R^30)⁻¹*Fintype.card (JetIndex d J₀ × G))
    (hleft : ∀ r w, ∃ L' E' : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r w).map σ₀.toRingHom = frequencyIdeal σ₀.toRingHom χ q hq (fun a => U a.1) J₀ r w + L' + E' ∧
      L'.rank ≤ bad ∧ ∀ i j, ‖E' i j‖ ≤ (2:ℝ)^(-((m:ℝ)*R^T))),
    let S' := S.map (targetEquiv N (Equiv.refl (Fin k → Fin d))).toAddMonoidHom
    let P := allowedLabels β (S' : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ (movingDirection β h₀) ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∀ (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ (m:ℝ)*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^((m:ℝ)*R^u)),
    let I := Subtype P × ((T₁ × (Fin k × β → G)) × W₀)
    let scale := (m:ℝ)*(D i₀)^(2*exponent d k)
    let radius := smoothR m
    let sz := ⌊scale*radius^cGrid⌋₊+1
    ∀ (Vars : Type) [Fintype Vars] [DecidableEq Vars] (d₁ : ℕ)
    (hfield : (Module.finrank ℚ K:ℝ) + Q484.Division.rootDiscr K ≤ (M i₀:ℝ)^e₁)
    (hcard : Fintype.card Vars = vcount)
    (fw : Q484.Local.complexBallApproximation K)
    (places : Finset (Ideal (𝓞 K)))
    (hnePlaces : places.Nonempty) (hs : ∀ v ∈ places, v.IsMaximal)
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)]
    (embed : ∀ v, K →+* Kv v) (hdense : ∀ v, DenseRange (embed v))
    [∀ v, IsUltrametricDist (Kv v)]
    (prime : ↥places → HeightOneSpectrum (𝓞 K)) (hprime : ∀ v, (prime v).asIdeal = v.val)
    (compat : ∀ v x, ‖embed v x‖ ≤ 1 → (prime v).valuation K x ≤ 1)
    (hn0 : ∀ v ∈ places, v ≠ ⊥)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ z : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K z)‖ ≤ 1)
    (hunit : ∀ v, ∀ z : 𝓞 K, z ∉ v.val → ‖embed v (algebraMap (𝓞 K) K z)‖ = 1)
    (w : ℝ) (hw₀ : (D i₀:ℝ)^(-exponent d k) ≤ w)
    (hweight₀ : w ≤ ∑ v ∈ places, (((Ideal.span {(p : ℤ)}).ramificationIdx' v *
      (Ideal.span {(p : ℤ)}).inertiaDeg' v : ℕ) : ℝ) / (Module.finrank ℚ K : ℝ))
    (reps : Ideal (𝓞 K) → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (hsep : ∀ v ∈ places, ∀ i σ, σ ∈ reps v i → conjEmbedding σ ∉ reps v i)
    (hweight : ∀ v ∈ places, ∀ i, radius ^ (-ηWeight) * (Module.finrank ℚ K : ℝ) ≤
      2 * ((reps v i).card : ℝ))
    (replacement : Ideal (𝓞 K) → SingleAlphabet (Fin k × β) d m → Matrix I I (MvPolynomial Vars K))
    (grid : Ideal (𝓞 K) → Vars → Fin sz → ℤ)
    (hinj : ∀ v ∈ places, ∀ a, Function.Injective (grid v a))
    (hdegree : (d₁:ℝ) ≤ scale * radius^b₀)
    (degree : ∀ v ∈ places, ∀ a i j, (replacement v a i j).totalDegree ≤ d₁)
    (point : ∀ v, Vars → Kv v)
    (hZ : ∀ v l a b, ‖embed v (single l a b)‖ ≤ (2:ℝ)^((m:ℝ)*radius^(z+1)))
    (he : ∀ v l a b, ‖embed v (single l a b) -
      MvPolynomial.eval (point v) (MvPolynomial.map (embed v) (replacement v.val l a b))‖ ≤
      (2:ℝ)^(-30*scale))
    (h₁ : Ideal (𝓞 K) → (Vars → Fin sz) → (Fin k → Fin d) → K)
    (left₁ : Ideal (𝓞 K) → (Vars → Fin sz) → Fin k × β → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (hd₁ : ∀ v ∈ places, ∀ i j, (c₀:K)*h₁ v i j ∈ (integralClosure ℤ K).toSubring)
    (ha₁ : ∀ v ∈ places, ∀ i (ψ : K →+* ℂ) j, ‖ψ (h₁ v i j)‖ ≤ b)
    (hsample : ∀ v ∈ places, ∀ i, ∃ J' : Ideal (𝓞 K), J' ≠ ⊥ ∧
      normalizedLogNorm J' ≤ scale*radius^(z-1)*Real.log 2 ∧
      (∀ r w x y, IdealClears J' (left₁ v i r w x y)) ∧
      ∀ r w (τ : K →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤ (2:ℝ)^(scale*radius^(z-1)))
    (hZ₁ : ∀ v ∈ places, ∀ (i : Vars → Fin sz) a,
      (replacement v a).map (MvPolynomial.eval (fun j => (grid v j (i j) : K))) =
      singleLetters T₁ (Subtype P) (left₁ v i)
        (jetRight χ q full J J₀ (movingDirection β (h₁ v i)) ζ P m) a)
    (tensor : (Fin k → Fin d) → MvPolynomial Vars L)
    (node : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ), φ ∈ reps v i →
      ∃ (g : (Matrix (Fin d) (Fin d) (ZMod (M i₀^k)))ˣ)
        (U : Fin k → Matrix (Fin d) (Fin d) ℂ),
        let y := weightedSampleDirection φ tensor (fun a => grid v a (i a)) U
        LocalModel (D i₀) E₀ (some accuracy) power K₀ C₀ g y
          φ.toRingHom q χ (h₁ v i) ζ (left₁ v i) ∧
        test (relabelGroup g S) y), False

theorem modelGridByTest {L : Type} [Field L] [NumberField L]
    (imag : L) (himag : imag^2 = -1)
    {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d)
    {p : ℕ} [Fact p.Prime] {e₁ power : ℕ} {E₀ z K₀ C₀ ηWeight accuracy : ℝ}
    (a c₀ : ℕ) (hc₀ : 0 < c₀) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z)
    (hz : 41 ≤ z) {vcount : ℕ} {b₀ cGrid : ℝ} :
    ∀ᶠ i in atTop,
    ∀ (test : AddSubgroup ((Fin k → Fin d) → ZMod (M i ^ k)) → ((Fin k → Fin d) → ℂ) → Prop),
    RawGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a (u+1) T A C i test →
    ModelGrid L imag M D k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a c₀ u T A C i test := by
  have scale := floor_scale hm hd hr hl
  have hk' : 0 < k := by omega
  filter_upwards [singleBudget scale hk hdim hc₀ A u hu,
    singleBudgetScale scale hk hdim hc₀ A (z-1) (by linarith), hd.eventually (eventually_ge_atTop 1)]
    with i orig sample hD test est
  unfold ModelGrid
  intro m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz Vars _ _ d₁ hfield hvars fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight replacement grid hinj hdegree degree point hZ he h₁ left₁ hd₁ ha₁ hsample hZ₁ tensor node
  obtain ⟨hv,hdv,hall⟩ := movingHeight β σ₀.toRingHom h₀ (fun j => σ₀ (h₀ j)) (fun _ => rfl) hb hd₀ ha₀
  obtain ⟨D₀,hne₀,hlog₀,hden₀,hsize₀⟩ := orig S' q hq χ hχ ζ hroot
    (movingDirection β h₀) (zero_le_one.trans hb) hb' hdv hall left den hne hlog hden hsize
  have hscale : (m:ℝ) ≤ scale' := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD (by unfold exponent; positivity))
  have hindex' : S'.index = m := (congrArg AddSubgroup.index (principalRowMap S)).trans hindex
  refine est σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM (fun j => σ₀ (h₀ j)) hsampled ζ hζ hroot
    (movingDirection β h₀) hv hB hB' (zero_le_one.trans hb) hb' hU hV hdv hall left hbad hleft
    D₀ hne₀ hlog₀ hden₀ hsize₀ Vars d₁ hfield hvars fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ reps hsep hweight replacement grid hinj
    hdegree degree point hZ he ?_ tensor ?_
  · intro v hv₁ i₁
    obtain ⟨_,hdv₁,hall₁⟩ := movingHeight β σ₀.toRingHom (h₁ v i₁)
      (fun j => σ₀ (h₁ v i₁ j)) (fun _ => rfl) hb (hd₁ v hv₁ i₁) (ha₁ v hv₁ i₁)
    obtain ⟨D₁,hne₁,hlog₁,hden₁,hsize₁⟩ := hsample v hv₁ i₁
    obtain ⟨D₂,hne₂,hlog₂,hden₂,hsize₂⟩ := sample S' q hq χ hχ ζ hroot
      (movingDirection β (h₁ v i₁)) (zero_le_one.trans hb) hb' hdv₁ hall₁ (left₁ v i₁)
      scale' hscale D₁ hne₁ hlog₁ hden₁ hsize₁
    rw [sub_add_cancel] at hlog₂ hsize₂
    refine ⟨D₂,hne₂,hlog₂,?_,?_⟩
    · intro l a b
      dsimp only
      rw [hZ₁ v hv₁ i₁ l]
      exact hden₂ l a b
    · intro φ l a b
      dsimp only
      rw [hZ₁ v hv₁ i₁ l]
      exact hsize₂ l φ.toRingHom a b
  · intro v hv₁ i₁ φ hφ
    obtain ⟨g,U',model,htest⟩ := node v hv₁ i₁ φ hφ
    exact ⟨g,U',model.localizedOfEq hk' S' hindex' idx hq hχ _ (hZ₁ v hv₁ i₁),htest⟩

theorem modelGridComparison (B : Type) [Field B] [NumberField B]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (p : ℕ) [Fact p.Prime]
    (e : ℕ) (z ηWeight : ℝ) (hz : 41 ≤ z) (hηWeight : 0 ≤ ηWeight)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (a c₀ : ℕ) (hc₀ : 0 < c₀) (u T A C : ℝ) (hT : 49 ≤ T) (hu : 45 ≤ u) (huz : u+3 ≤ z) :
    ∃ accuracy : ℝ, 0 < accuracy ∧ ∀ (power : ℕ) (η₀ E₀ c K₀ C₀ : ℝ),
    0 < η₀ → 2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c →
    10*c ≤ z → 0 ≤ C₀ →
    ∀ (vcount : ℕ) (b₀ cGrid : ℝ), b₀+2 ≤ cGrid → ∃ t : ℝ, 0 < t ∧ ∀ {b : ℕ → ℝ}, (∀ᶠ i in atTop, 1 ≤ b i) →
    (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (D i)) →
    ∀ᶠ j in atTop,
    ModelGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a c₀ u T A C j
      (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ∧
    ModelGrid B imag M D k d p e power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a c₀ u T A C j
      (fun S y => Four S (D j) (b j) (M j) y) := by
  obtain ⟨accuracy,hpos,run⟩ := rawGridComparison B imag himag hm hd hr hl hk hdim p e
    z ηWeight hz hηWeight targets data ext flux seed a (u+1) T A C hT (by linarith) (by linarith)
  refine ⟨accuracy,hpos,?_⟩
  intro power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  obtain ⟨t,ht,run'⟩ := run power η₀ E₀ c K₀ C₀ hη₀ hE₀ hc hzc hC₀ vcount b₀ cGrid hbc
  refine ⟨t,ht,?_⟩
  intro b hb hlog
  have bridge := modelGridByTest imag himag hm hd hr hl hk hdim
    (p := p) (e₁ := e) (power := power) (E₀ := E₀) (K₀ := K₀) (C₀ := C₀)
    (ηWeight := ηWeight) (accuracy := accuracy) a c₀ hc₀ u T A C hT hu huz hz (vcount := vcount) (b₀ := b₀) (cGrid := cGrid)
  filter_upwards [run' hb hlog, bridge] with j ex use₁
  constructor
  · exact use₁ (fun S y => Close S (D j) η₀ ((2:ℝ)^(-(((M j:ℝ)*D j^(2*exponent d k))*smoothR (M j)^t))) y) ex.1
  · exact use₁ (fun S y => Four S (D j) (b j) (M j) y) ex.2

#print axioms modelGridComparison
end Q484.CompareFull










