import Q484.CompareFull.PhysicalRelabel
import Q484.CompareFull.TransportField
import Q484.General.MovingDirection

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

/-- Assemble a field-valued network from single-register shifts and algebraic
jet letters. The embedded direction, root of unity, and characters are shared
across all terms and every occurrence of each letter. -/
theorem physicalField : ∀ (k₁ d r m : ℕ) (D E z initial : ℝ)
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
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let cap := (2:ℝ)^(Q*R₁^z)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ {F : Type} [Field F] (κ : (ZMod N)ˣ) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (τ : F →+* ℂ) (letters : Ξ → Matrix X₀ X₀ F),
    ∀ (ζ : F) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ₀ : α × β → G → G →* Fˣ) (h₀ : (α → Fin d) → F),
    let h := fun i => τ (h₀ i)
    ∀ (hindex : S.index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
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
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (q' r) p j - singleFreq (q' r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (q' (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (q' (reg l))
      ∃ Z₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F,
      ∃ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      letters l = fieldOriginalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀.map τ - U * mat l * V = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l, ¬ shift l →
      letters l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : F) * movingDirection β h₀ i j) χ₀ (ζ ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    let A := Fin (total*steps) × Bool
    ∀ (indices : Finset ℕ) (coeff : A → ℕ → F) (digits : A → ℕ → List Ξ)
    (corr : A → Matrix X₀ X₀ F)
    (out : Matrix (sliceEndpoint H₀ total N steps) X₀ F)
    (input : Matrix X₀ (sliceEndpoint H₀ total N steps) F)
    (ht : (indices.card : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ r)
    (hw : ∀ t j, j ∈ indices → ‖τ (coeff t j)‖ ≤ cap)
    (hc : ∀ t x y, ‖τ (corr t x y)‖ ≤ cap)
    (ho : ∀ x y, ‖τ (out x y)‖ ≤ cap) (hi : ∀ x y, ‖τ (input x y)‖ ≤ cap)
    (hZ : ∀ l x y, ‖τ (letters l x y)‖ ≤ cap)
    (hr : ∀ t, (((corr t).map τ).rank : ℝ) ≤ initial * Fintype.card X₀),
    let ops := (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod) + corr
    PhysicalAt k₁ d r m D E z initial target power K C (relabelGroup g S) direction
      (H := H₀) (b := total) (N₀ := N) (s₀ := steps)
      ((sliceMatrix ops word out input).map τ) := by
  intro k₁ d r m D E z initial target power K C S direction
    R₁ α a₀ n J J₀ N count β k Ξ G _ _ _ _ _ s P Q cap W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    F _ κ g τ letters ζ hζ χ₀ h₀ h hindex shift reg M₀ D' hDM hem hdir hM hD e B hB
    qG hqG q' χ hχ hχ₀ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right
    H₀ total steps A indices coeff digits corr out input ht hlen hw hc ho hi hZ hr ops
  refine physicalRelabel k₁ d r m D E z initial target power K C S direction s κ g τ letters
    hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB qG hqG χ hχ enum hside l₀ hsign
    cell mat hdiam hcell hmat ?_ ?_ indices coeff digits corr out input ht hlen hw hc ho hi hZ hr
  · intro l hl
    obtain ⟨Z₀, L, E₀, he, hs, hL, hE⟩ := left l hl
    refine ⟨Z₀.map τ, L, E₀, ?_, hs, hL, hE⟩
    change (letters l).map τ = _
    rw [he, transport_field_shift]
  · intro l hl
    change (letters l).map τ = _
    rw [right l hl]
    exact transport_field_right τ F₁ m J J₀ (movingDirection β h₀) χ₀ ζ qG (s l)
      χ hχ₀ κ hζ (P := allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
      (movingDirection β h) (fun i j =>
        congrArg (fun A => A i j) (movingDirection_map β h₀ τ))

#print axioms physicalField
end Q484.CompareFull
