import Q484.CompareFull.LocalizedField
import Q484.CompareFull.ExpandAlphabet

namespace Q484.CompareFull
open Q484.TraceNext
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
set_option maxRecDepth 16384

/-- The field letters indexed by one register and one bounded frequency, together
with the two jet signs, supply the entire localized alphabet. -/
theorem alphabetLocalized : ∀ (k₁ d m : ℕ) (D E : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (direction : (Fin k₁ → Fin d) → ℂ),
    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (hk : 0 < k₁),
    let P := (m:ℝ)*D^(2*a₀)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ {F : Type} [Field F] (κ : (ZMod N)ˣ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (τ : F →+* ℂ)
    (left : α × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (ζ : F) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ₀ : α × β → G → G →* Fˣ) (h₀ : (α → Fin d) → F),
    let h := fun i => τ (h₀ i)
    ∀ (hindex : S.index = m)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1)
    (hem : globalFullTransform M₀ h = direction)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r)),
    let q' := globalFrequencies κ (↑g⁻¹) qG
    ∀ (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hχ₀ : ∀ r a b, (χ r a b : ℂ) = τ (χ₀ r a b : F))
    (hside : (B:ℝ) ≤ P*R₁^C)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : α × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (q' r) p j - singleFreq (q' r) q j).natAbs ≤ B)
    (hcell : ∀ r u i j, mat r u i j ≠ 0 → cell r i = cell r j)
    (hmat : ∀ r u i j, ‖mat r u i j‖ ≤ 2^(P*R₁^C))
    (hleft : ∀ r u,
      let U := simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (q' r)
      let V := simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (q' r)
      ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      (left r u).map τ - U * mat r u * V = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4))))),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    let right := jetRight χ₀ qG F₁ J J₀ (movingDirection β h₀) ζ
      (allowedLabels β (S : Set ((α → Fin d) → ZMod N))) m
    LocalizedLetters D E target power K C S g direction τ X₀
      (singleLetters T₁ Y₁ left right) H₀ total N steps := by
  intro k₁ d m D E target power K C S direction
    R₁ α a₀ n J J₀ N count β k G _ _ _ _ _ hk P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    F _ κ g τ left ζ hζ χ₀ h₀ h hindex M₀ D' hDM hem hdir hM hD e B hB
    qG hqG q' χ hχ hχ₀ hside Cell cell mat hdiam hcell hmat hleft
    H₀ total steps right
  let Ξ := SingleAlphabet (α × β) d m
  let s : Ξ → ℤ := Sum.elim (fun _ => 0) (fun a => a.val)
  let shift : Ξ → Prop := Sum.elim (fun _ => True) (fun _ => False)
  let reg : Ξ → α × β := Sum.elim Prod.fst (fun _ => (⟨0,hk⟩, Classical.arbitrary β))
  let A : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ :=
    Sum.elim (fun p => mat p.1 p.2) (fun _ => 0)
  let enum : Fin n ≃ (α → Fin d) := Fintype.equivOfCardEq (by simp [α,n,Fintype.card_fun])
  refine localizedField k₁ d m D E target power K C S direction s κ g τ
    (singleLetters T₁ Y₁ left right) ζ hζ χ₀ h₀ hindex shift reg M₀ D' hDM hem hdir hM hD
    e B hB qG hqG χ hχ hχ₀ enum hside (.inr ⟨1,by decide⟩) ?_ cell A hdiam ?_ ?_ ?_ ?_
  · rintro (p | a)
    · exact Nat.zero_le _
    · exact a.property.le
  · rintro (p | a) i j hij
    · exact hcell p.1 p.2 i j hij
    · exact (hij rfl).elim
  · rintro (p | a) i j
    · exact hmat p.1 p.2 i j
    · change ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]
      positivity
  · rintro (p | a) hl
    · obtain ⟨L,E₀,he,hL,hE⟩ := hleft p.1 p.2
      exact ⟨left p.1 p.2,L,E₀,rfl,he,hL,hE⟩
    · exact False.elim hl
  · rintro (p | a) hl
    · exact (hl trivial).elim
    · rfl

#print axioms alphabetLocalized
end Q484.CompareFull
