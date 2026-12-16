import Q484.PositiveSection.LetterMixBlocks
import Q484.PositiveSection.LetterWordFinite
import Q484.Main.RelabelWord
namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners Q484.Upper Q484.MovingCompare Q484.Scales Filter
open scoped NumberField Classical
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem letterMixAny {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a c b : ℕ) (ha : k+180 ≤ a) :
    ∀ᶠ i in atTop, let r := smoothR (m i)
    let w := (m i:ℝ)*r^(a:ℝ)
    let W := (m i:ℝ)*r^((a+5:ℕ):ℝ)
    let J := jetOrder (m i)
    let J₀ := m i * ⌈r⌉₊^(k+65)
    ∀ {α β σ K G Ξ S : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      [Fintype σ] [DecidableEq σ] [Field K] [NumberField K]
      [Group G] [Fintype G] [DecidableEq G] {d N k₂ : ℕ} [NeZero N]
      (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop)
      [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
      (full : Finset σ) (letter : Ξ → (Fin k₂ → ℤ) ⊕ Finset (Fin k₂))
      (s : Ξ → ℤ) (Z : S → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (U : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
      (pick : Ξ × (α × β) → S)
      (v : ↥(allSelections α (β × Fin d)) → σ → K)
      (χ : α × β → G → G →* Kˣ) (ζ : K) (Q : α × β → G → Fin d → ZMod N),
      (∀ l mask, letter l = Sum.inr mask → s l = 1 ∨ s l = -1) →
      (∀ i j, ((1 : ℕ) : K) * v i j ∈ (integralClosure ℤ K).toSubring) →
      (∀ ψ : K →+* ℂ, ∀ i j, ‖ψ (v i j)‖ ≤ 1) →
      (∀ p, Function.Injective (χ p)) → ζ ^ N = 1 →
      Fintype.card ↥(allSelections α (β × Fin d)) ≤ ⌈r⌉₊^(k+3) →
      Fintype.card σ ≤ ⌈r⌉₊^(k+3) → Fintype.card G ≤ (m i)^b →
      1 ≤ Fintype.card (JetIndex d J₀ × G) →
      Fintype.card (α × β) ≤ ⌈r⌉₊^2 →
      let T := RetainedBox full (m i) J
      let X := Subtype P₀ × ((T × (α × β → G)) × (α × β → JetIndex d J₀))
      (Fintype.card X : ℝ) ≤ (2:ℝ)^w →
      ((1-U).rank:ℝ)*r^31 ≤ Fintype.card (JetIndex d J₀ × G) * (2*(c:ℝ)) →
      (∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List (Option S)),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun t => Option.elim t 1 Z * U) digits w ((2:ℝ)^w))) →
      let A := letterBlocks P₀ full (m i) J J₀ letter s (fun p => Z (pick p)) v χ ζ Q
      let C := globalBlocks (fun _ : Subtype P₀ => globalShiftJointField T (fun _ : α × β => U))
      ((1-C).rank:ℝ)*r^29 ≤ Fintype.card X * (8*(c:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List Ξ),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f * C) digits W ((2:ℝ)^W)) := by
  filter_upwards [letterMixBlocks scale hk a c b ha] with i hm
  intro r w W J J₀ α β σ K G Ξ S _ _ _ _ _ _ _ _ _ _ _ d N k₂ _ P₀ _ _ full letter s Z U pick v χ ζ Q
    hs hv hv' hχ hζ hsel hσ hG hd ht T X hx hU hw A C
  have run (L : Finset Ξ) :
      ((1-C).rank:ℝ)*r^29 ≤ Fintype.card X * (8*(c:ℝ)) ∧
      ∀ {n l : ℕ} (x : ℝ) (digits : Fin (n*l) × Bool → ℤ → List ↥L),
        (∀ t y, (digits t y).length ≤ k * (3 * 2^k)) →
        Nonempty (WordSize (n := n) (l := l) x (fun f => A f.val * C) digits W ((2:ℝ)^W)) := by
    let f := fun p : ↥L × (α × β) => pick (p.1.val,p.2)
    refine hm P₀ full (fun l : ↥L => letter l.val) (fun l => s l.val) (Z ∘ f) U id v χ ζ Q
      (fun l => hs l.val) hv hv' hχ hζ hsel hσ hG hd ht hx hU ?_
    intro n l x digits hlen
    obtain ⟨hword⟩ := hw (n := n) (l := l) x (fun a j => (digits a j).map (Option.map f))
      (fun a j => by simpa only [List.length_map] using hlen a j)
    exact Q484.Main.relabel_word Z U f digits hword
  refine ⟨(run ∅).1, ?_⟩
  exact letterWordFinite (fun f => A f * C) (fun L => (run L).2)

end Q484.PositiveSection
#print axioms Q484.PositiveSection.letterMixAny
