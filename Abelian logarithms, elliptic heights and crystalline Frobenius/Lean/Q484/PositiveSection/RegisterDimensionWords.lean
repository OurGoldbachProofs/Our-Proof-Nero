import Q484.PositiveSection.RegisterPhysicalWordData

namespace Q484.PositiveSection
open Q484.FourierCut Q484.Criterion Q484.Tensor Q484.Scales Q484.Main Q484.Upper
open Q484.Smooth Q484.Stopping Q484.Corners Q484.Compression Q484.Readout Q484.Arch
open Q484.MovingCompare Filter Matrix
open scoped Classical Fin.CommRing
set_option Elab.async false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 80000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true

def dimensionWords (m k d₀ g cc n d : ℕ) : Prop :=
  let R := smoothR m
  let a := d₀+2+(62*(g+1)+4)+130
  let w₀ := (m : ℝ)*R^(a : ℝ)
  let W := (m : ℝ)*R^((a+5 : ℕ) : ℝ)
  let J := jetOrder m
  let J₀ := m * ⌈R⌉₊^(k+65)
  let β := Fin ⌈X m^3⌉₊
  let N := m^k
  let G := Multiplicative (FullGrid (Fin n) N)
  let Y := JetIndex d J₀ × FullGrid (Fin n) N
  let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
  ∀ [NeZero N] {K T : Type} [Field K] [NumberField K] {d' : ℕ}
    (P₀ : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (F₁ : Finset (P₁ ⊕ (Fin k → β))) (Q₀ : Fin k × β → G → Fin d → ZMod N) (slot : T → Fin k ↪ Fin d'),
    let Ξ := T × ((Fin k → ℤ) ⊕ Finset (Fin k))
    let F := Ξ × (Fin k × β)
    ∀ (raw : F → Matrix Y Y K) (U : Matrix Y Y K) (χ₀ : G → G →* Kˣ) (ζ : K)
      (w : ↥(allSelections (Fin k) (β × Fin d)) → P₁ ⊕ (Fin k → β) → K),
      Function.Injective χ₀ → ζ^N = 1 →
      (∀ i j, ((1 : ℕ) : K) * w i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ 1) →
      let χ := fun _ : Fin k × β => χ₀
      let A := letterBlocks (G := G) P₀ F₁ m J J₀ (towerLetter slot) towerSign raw w χ ζ Q₀
      let B := RetainedBox F₁ m J
      let I := Subtype P₀ × ((B × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
      Fintype.card I ≤ 2^(auxU k m/2) →
      ((1-U).rank : ℝ)*R^31 ≤ (Fintype.card Y : ℝ)*(2*(cc : ℝ)) →
      (∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List (Option F)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => Option.elim i 1 raw * U)
          digits w₀ ((2 : ℝ)^w₀))) →
      let corr := globalBlocks (fun _ : Subtype P₀ =>
        globalShiftJointField (G := G) B (fun _ : Fin k × β => U))
      ((1-corr).rank : ℝ)*R^29 ≤ (Fintype.card I : ℝ)*(8*(cc : ℝ)) ∧
      ∀ {n' l' : ℕ} (x : ℝ) (digits : Fin (n'*l') × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n') (l := l') x (fun i => A i * corr) digits W ((2 : ℝ)^W))

theorem dimensionWords_eventually {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d₀ g cc n d : ℕ)
    (hd : k+180 ≤ d₀+2+(62*(g+1)+4)+130) :
    ∀ᶠ i in atTop, dimensionWords (m i) k d₀ g cc n d := by
  refine (letterMixInstalled scale hk (d₀+2+(62*(g+1)+4)+130) cc n
    d hd).mono ?_
  intro i run
  unfold dimensionWords
  intro R a w₀ W J J₀ β N G Y P₁ nz K T _ _ d' P₀ _ _ F₁ Q₀ slot Ξ F raw U χ₀ ζ w
    hχ hζ hw hw' χ A B I hcard hU hwords
  have hfin : (inferInstance : Fintype Y) =
      (inferInstance : Fintype (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  have hdec : (inferInstance : DecidableEq Y) =
      (inferInstance : DecidableEq (JetIndex d J₀ × G)) := Subsingleton.elim _ _
  unfold inferInstance at hfin hdec
  rw [hfin, hdec] at hU hwords
  specialize run (K := K) (Ξ := Ξ) (S := F) (k₂ := d') P₀ F₁ (towerLetter slot) towerSign
    raw U (fun p : F => p) w χ ζ Q₀ (fun l _ _ => towerSign_eq l) hw hw' (fun _ => hχ)
    hζ
  specialize run hcard
  specialize run hU
  have h := run @hwords
  intro corr
  constructor
  · convert h.1 using 1 <;> congr! <;> try apply Subsingleton.elim
  intro n' l' x digits hlen
  convert h.2 (n := n') (l := l') x digits hlen using 1 <;> congr! <;>
    try apply Subsingleton.elim
  all_goals subst_vars <;> congr! <;> try apply Subsingleton.elim

end Q484.PositiveSection

