import Q484.QuantFull.DenCost
import Q484.QuantFull.ModelGridJet
import Q484.QuantFull.ModelTrueApprox
import Q484.QuantFull.Stopped

namespace Q484.QuantTheta
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.Upper Q484.Quant Q484.Main Q484.Readout Q484.CompareFull Q484.Scales Q484.MovingCompare Filter
open scoped NumberField Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L] [CharZero L] [IsUltrametricDist L] {r u : ℕ} {E : ℝ} {z : ι → L}

theorem movingModelTrue {seq : QuantitativeInput r u E z}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C γ lam : ℝ} {b : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b) (hC : ScaleBound b u C)
    (hγ : 0 < γ) (hγ' : γ < 1) (hl : 0 < lam)
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v₀ : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A C τ U v₀ p stage aux M)
    (B : Type) [Field B] [CharZero B] {d : ℕ} (e : Fin d ≃ Letter ι)
    (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime] :
    let k := Fintype.card ι * r
    let D := fun i => ⌈stageD γ lam (seq.powerStage A i (stage i))⌉₊
    let a := (1+seq.θ)*exponent d k
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let J₀ := jetOrder m
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let ε := (2:ℝ)^(-30*((m:ℝ)*(D i:ℝ)^a))
    ∀ [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra B K]
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ^N = 1)
    (places : Finset (Ideal (𝓞 K)))
    (Kv : ↥places → Type) [∀ v, NormedField (Kv v)] [∀ v, IsUltrametricDist (Kv v)]
    (embed : ∀ v, K →+* Kv v)
    (hover : ∀ v ∈ places, v.LiesOver (Ideal.span {(p : ℤ)}))
    (hnorm : ∀ v, ‖embed v (p : K)‖ = (p : ℝ)⁻¹)
    (hint : ∀ v, ∀ y : 𝓞 K, ‖embed v (algebraMap (𝓞 K) K y)‖ ≤ 1)
    (hunit : ∀ v, ∀ y : 𝓞 K, y ∉ v.val → ‖embed v (algebraMap (𝓞 K) K y)‖ = 1)
    (v : ↥places) (point : ι → Kv v) (lift : Kv v →+* L)
    (isom : ∀ x, ‖lift x‖ = ‖x‖) (hp : ∀ j, lift (point j) = z j)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (left : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (poly : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial ι K))
    (he : ∀ r t l j, ‖embed v (left r t l j) -
      MvPolynomial.eval point (MvPolynomial.map (embed v) (poly r t l j))‖ ≤ ε),
    let h₀ := fun j => pureCoordinates k (jetDirection ι K) (wordEquiv k e j)
    let tens := fun j => MvPolynomial.map (algebraMap B K) (gridJets B seq i e j)
    let single := singleLetters (RetainedBox full m J) (Subtype P) left
      (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m)
    ∀ l x y, ‖embed v (single l x y) - MvPolynomial.eval point (MvPolynomial.map (embed v)
      (modelReplacement P full m J J₀ poly tens χ ζ q l x y))‖ ≤ ε := by
  intro k D a
  have ht := seq.ht
  have ha : 0 < a := by unfold a exponent; positivity
  obtain ⟨scale,receive⟩ := hs.receiver hr hA hb hC hγ hγ' hl stop.range
  filter_upwards [denCost (p:=p) scale hk hdim ha,receive (a+1) (by positivity)]
    with i cost reci
  intro m N β R J J₀ P₁ full ε nz nb G K _ _ _ _ _ _ q hq χ ζ hχ hζ places Kv _ _ embed
    hover hnorm hint hunit v point lift isom hp P _ _ left poly he h₀ tens single
  obtain ⟨hx,hy,hxy⟩ := modelGridJet B seq i e (embed v) point lift isom hp reci.2.2
  exact modelTrueApprox P full m J J₀ poly tens χ ζ q left h₀ (embed v) point
    (by unfold ε; positivity) he hχ hζ (hint v) (by positivity) hx hy hxy
    (cost q hq places Kv embed hover hnorm hint hunit v)

#print axioms movingModelTrue
end Q484.QuantTheta
