import Q484.Local.MixRatesInstalled
import Q484.PositiveSection.RegisterPhysicalWordData
namespace Q484.PositiveSection
open Q484.Main Q484.Readout Q484.Stopping Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Arch
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical Fin.CommRing
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

def RegisterPhysicalRates (m k d₀ g n : ℕ) : Prop :=
  let R := smoothR m
  let a := d₀+2+(62*(g+1)+4)+130
  let w₀ := (m : ℝ)*R^(a : ℝ)
  let W := (m : ℝ)*R^((a+5 : ℕ) : ℝ)
  let J := jetOrder m
  let J₀ := m * ⌈R⌉₊^(k+65)
  let β := Fin ⌈X m^3⌉₊
  let d := Fintype.card (Fin 1 × Letter (Fin n))
  let N := m^k
  let G := Multiplicative (FullGrid (Fin n) N)
  let Y := JetIndex d J₀ × FullGrid (Fin n) N
  let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
  let F₁ := collapsedFull P₁ (Fin k → β)
  ∀ [NeZero N] {K T : Type} [Field K] [NumberField K] {d' : ℕ}
    {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K₀)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (S₀ : AddSubgroup ((Fin k → Letter (Fin n)) → ZMod N)) (slot : T → Fin k ↪ Fin d'),
    let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let F := Ξ × (Fin k × β)
    ∀ (raw : F → Matrix Y Y K) (U : Matrix Y Y K) (χ₀ : G → G →* Kˣ) (ζ : K)
      (w : ↥(allSelections (Fin k) (β × Fin d)) → P₁ ⊕ (Fin k → β) → K),
      Function.Injective χ₀ → ζ^N = 1 →
      (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) →
      let e₀ := (targetEquiv N (targetWord k (flattenShift n))).toAddMonoidHom
      let P₀ := allowedLabels β (S₀.map e₀ : Set _)
      let χ := fun _ : Fin k × β => χ₀
      let Q₀ := fun _ : Fin k × β => fun x : G => (shiftQ (flattenShift n) N x).toAdd
      let A := letterBlocks (G := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign raw w χ ζ Q₀
      let B := RetainedBox F₁ m J
      let I := Subtype P₀ × ((B × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      Fintype.card I ≤ 2^(auxU k m/2) →
      letterRates p place w₀ (fun i : Option F => Option.elim i 1 raw * U) →
      let corr := globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (G := G) B (fun _ : Fin k × β => U))
      letterRates p place W (fun i => A i * corr)

theorem registerPhysicalRates {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d₀ g n : ℕ)
    (ha : k+180 ≤ d₀+2+(62*(g+1)+4)+130) :
    ∀ᶠ i in atTop, RegisterPhysicalRates (m i) k d₀ g n := by
  refine (mixRatesInstalled scale hk (d₀+2+(62*(g+1)+4)+130) n
    (Fintype.card (Fin 1 × Letter (Fin n))) ha).mono ?_
  intro i run
  unfold RegisterPhysicalRates
  intro r a w W J J₀ β d N G Y P₁ full nz K T _ _ k₂ K₀ _ _ _ p _ place _ _ S₀ slot Ξ S raw U χ₀ ζ v
    hχ hζ hv hv' e₀ P₀ χ Q A B X hx hw corr
  specialize run (K := K) (Ξ := Ξ) (S := S) (k₂ := k₂) p place P₀ full (towerLetter slot)
    towerSign raw U id v χ ζ Q (fun l _ _ => towerSign_eq l) hv hv' (fun _ => hχ) hζ
  specialize run hx
  have hfin : (inferInstance : Fintype Y) =
      (inferInstance : Fintype (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  have hdec : (inferInstance : DecidableEq Y) =
      (inferInstance : DecidableEq (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  unfold inferInstance at hfin hdec
  rw [hfin,hdec] at hw
  have res := run hw
  with_reducible
    convert res using 1 <;> congr! <;> try apply Subsingleton.elim

end Q484.PositiveSection
