import Q484.QuantFull.ThetaPhysicalRelabel

namespace Q484.QuantTheta
open Q484.CompareFull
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

def LocalizedLetters (θ : ℝ) {k₁ d m : ℕ} (D E : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    {Ξ F : Type} [Field F] (τ : F →+* ℂ)
    (I : Type) [Fintype I] [DecidableEq I] (letters₀ : Ξ → Matrix I I F)
    (H b N₀ s₀ : ℕ) : Prop :=
  ∀ result : ∀ (X₁ : Type) [Fintype X₁] [DecidableEq X₁], (Ξ → Matrix X₁ X₁ F) → ℕ → ℕ → ℕ → ℕ → Prop,
   (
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
    (s : Ξ → ℤ),
    let P := (m:ℝ)*D^((1+θ)*a₀)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X₀ := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (κ : (ZMod N)ˣ) (letters : Ξ → Matrix X₀ X₀ F),
    let Z := fun l => (letters l).map τ
    ∀ (hindex : S.index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (hem : globalFullTransform M₀ h = direction)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r)),
    let q' := globalFrequencies κ (↑g⁻¹) qG
    ∀ (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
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
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀ - U * mat l * V = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l, ¬ shift l →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar κ.val ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    result X₀ letters H₀ total N steps) → result I letters₀ H b N₀ s₀

def EmbeddedStation (θ : ℝ) {k₁ d m : ℕ} (D E : ℝ)
    (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    {Ξ F : Type} [Field F] (τ : F →+* ℂ)
    (r : ℕ) (z initial : ℝ)
    (I : Type) [Fintype I] [DecidableEq I] (letters₀ : Ξ → Matrix I I F)
    (H b N₀ s₀ : ℕ) : Prop :=
    let R₁ := smoothR m
    let P := (m:ℝ)*D^((1+θ)*exponent d k₁)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let cap := (2:ℝ)^(Q*R₁^z)
    let A := Fin (b*s₀) × Bool
    ∀ (indices : Finset ℕ) (coeff : A → ℕ → F) (digits : A → ℕ → List Ξ)
    (corr : A → Matrix I I F)
    (out : Matrix (sliceEndpoint H b N₀ s₀) I F)
    (input : Matrix I (sliceEndpoint H b N₀ s₀) F)
    (ht : (indices.card : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ r)
    (hw : ∀ t j, j ∈ indices → ‖τ (coeff t j)‖ ≤ cap)
    (hc : ∀ t x y, ‖τ (corr t x y)‖ ≤ cap)
    (ho : ∀ x y, ‖τ (out x y)‖ ≤ cap) (hi : ∀ x y, ‖τ (input x y)‖ ≤ cap)
    (hZ : ∀ l x y, ‖τ (letters₀ l x y)‖ ≤ cap)
    (hr : ∀ t, (((corr t).map τ).rank : ℝ) ≤ initial * Fintype.card I),
    let ops := (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters₀).prod) + corr
    PhysicalAt θ k₁ d r m D E z initial target power K C (relabelGroup g S) direction
      (H := H) (b := b) (N₀ := N₀) (s₀ := s₀)
      ((sliceMatrix ops word out input).map τ)

theorem LocalizedLetters.station {θ : ℝ} {k₁ d m : ℕ} {D E : ℝ}
    {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ}
    {direction : (Fin k₁ → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I F}
    {H b N₀ s₀ : ℕ}
    (hlocal : LocalizedLetters θ D E target power K C S g direction τ I letters₀ H b N₀ s₀)
    (r : ℕ) (z initial : ℝ) :
    EmbeddedStation θ D E target power K C S g direction τ r z initial I letters₀ H b N₀ s₀ := by
  refine hlocal (EmbeddedStation θ D E target power K C S g direction τ r z initial) ?_
  intro R₁ α a₀ n J J₀ N count β k G _ _ _ _ _ s P W₀ P₁ F₁ I₁ Y₁ T₁ X₀
    κ letters Z hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB
    qG hqG q' χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right
    H₀ total steps
  exact physicalRelabel θ k₁ d r m D E z initial target power K C S direction
    s κ g τ letters hindex shift reg M₀ D' hDM h hem hdir hM hD e B hB qG hqG
    χ hχ enum hside l₀ hsign cell mat hdiam hcell hmat left right

#print axioms LocalizedLetters.station
end Q484.QuantTheta

