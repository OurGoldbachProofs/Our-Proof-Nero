import Q484.CompareFull.AlphabetLocalized

namespace Q484.CompareFull
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F G : Type} [Field F] [Group G] [Fintype G] [DecidableEq G]

noncomputable def localCharacter (τ : F →+* ℂ) (χ : G → G →* Fˣ) (a : G) : G →* ℂˣ :=
  (Units.map τ.toMonoidHom).comp (χ a)

theorem localCharacter_injective (τ : F →+* ℂ) (χ : G → G →* Fˣ)
    (hχ : Function.Injective χ) : Function.Injective (localCharacter τ χ) := by
  intro a b he
  apply hχ
  ext c
  apply τ.injective
  exact congrArg (fun f : G →* ℂˣ => (f c : ℂ)) he

variable {k d m : ℕ} [NeZero (m^k)]
local notation "β" => Fin ⌈(X m)^3⌉₊
local notation "R₀" => (Fin k × β)
local notation "A₀" => (JetIndex d (jetOrder m) × G)

/-- Data for one embedding. The character is obtained by applying that embedding
to the field-valued character on each register. -/
def LocalModel (D E : ℝ) (target : Option ℝ) (power : ℕ) (K C : ℝ)
    (g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ)
    (direction : (Fin k → Fin d) → ℂ) (τ : F →+* ℂ)
    (q : R₀ → G → Fin d → ZMod (m^k)) (χ : R₀ → G → G →* Fˣ)
    (h₀ : (Fin k → Fin d) → F) (ζ : F)
    (left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F) : Prop :=
  let R := smoothR m
  let P := (m:ℝ)*D^(2*exponent d k)
  let h := fun i => τ (h₀ i)
  ∃ (κ : (ZMod (m^k))ˣ) (M V : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (B : ℕ) (Cell : Type) (cell : R₀ → A₀ → Cell)
    (mat : R₀ → BoundedFrequency d m → Matrix A₀ A₀ ℂ),
    let q' := globalFrequencies κ (↑g⁻¹) q
    τ ζ = ZMod.stdAddChar κ.val ∧
    (∀ t, V t * M t = 1) ∧ globalFullTransform M h = direction ∧
    (∀ i, ‖h i‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖M t i j‖ ≤ (m:ℝ)^power) ∧
    (∀ t i j, ‖V t i j‖ ≤ (m:ℝ)^power) ∧
    1 ≤ B ∧ (B:ℝ) ≤ P*R^C ∧
    (∀ r x y, cell r x = cell r y → ∀ j,
      (singleFreq (q' r) x j - singleFreq (q' r) y j).natAbs ≤ B) ∧
    (∀ r u i j, mat r u i j ≠ 0 → cell r i = cell r j) ∧
    (∀ r u i j, ‖mat r u i j‖ ≤ 2^(P*R^C)) ∧
    ∀ r u,
      let U := simplexSampleU (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (M r.1) (q' r)
      let W := simplexSampleD (RingHom.id ℂ) (localCharacter τ (χ r)) (jetOrder m) (V r.1) (q' r)
      ∃ L E₀ : Matrix A₀ A₀ ℂ,
      (left r u).map τ - U * mat r u * W = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R^30)⁻¹*Fintype.card A₀ ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R^(target.elim 2 (fun t => max (E+3) t + 4))))

theorem LocalModel.localized [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ left)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let right := jetRight χ q full J (jetOrder m) (movingDirection β h₀) ζ P m
    let single := singleLetters (RetainedBox full m J) (Subtype P) left right
    LocalizedLetters D E target power K C S g direction τ _ single H (d^k*full.card) (m^k)
      (gridS k m) := by
  obtain ⟨κ,M,V,B,Cell,cell,mat,hζ,hDM,hem,hdir,hM,hV,hB,hside,hdiam,hcell,hmat,hleft⟩ := model
  exact alphabetLocalized k d m D E target power K C S direction hk κ g τ left ζ hζ χ h₀
    hindex M V hDM hem hdir hM hV idx B hB q hq (fun r => localCharacter τ (χ r))
    (fun r => localCharacter_injective τ (χ r) (hχ r)) (fun _ _ _ => rfl) hside cell mat
    hdiam hcell hmat hleft

theorem LocalModel.localizedOfEq [Nonempty β]
    {D E : ℝ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
    {direction : (Fin k → Fin d) → ℂ} {τ : F →+* ℂ}
    {q : R₀ → G → Fin d → ZMod (m^k)} {χ : R₀ → G → G →* Fˣ}
    {h₀ : (Fin k → Fin d) → F} {ζ : F}
    {left : R₀ → BoundedFrequency d m → Matrix A₀ A₀ F}
    (model : LocalModel D E target power K C g direction τ q χ h₀ ζ left)
    (hk : 0 < k) (S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))) (hindex : S.index = m)
    (idx : Fin (k*(⌈(X m)^3⌉₊*d)) ≃ Fin k × β × Fin d)
    (hq : ∀ r, Function.Bijective (q r)) (hχ : ∀ r, Function.Injective (χ r)) :
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^k)) ×
      (R₀ → JetIndex d (jetOrder m))) × (Fin (k*(⌈(X m)^3⌉₊*d)) → Fin (m^k))))
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod (m^k)))
    let right := jetRight χ q full J (jetOrder m) (movingDirection β h₀) ζ P m
    let single := singleLetters (RetainedBox full m J) (Subtype P) left right
    let I := Subtype P × ((RetainedBox full m J × (R₀ → G)) × (R₀ → JetIndex d (jetOrder m)))
    ∀ (Z : SingleAlphabet R₀ d m → Matrix I I F), (∀ a, Z a = single a) →
    LocalizedLetters D E target power K C S g direction τ I Z H (d^k*full.card) (m^k)
      (gridS k m) := by
  intro P₁ full J H P right single I Z hZ
  rw [funext hZ]
  exact model.localized hk S hindex idx hq hχ

#print axioms LocalModel.localizedOfEq
#print axioms LocalModel.localized
end Q484.CompareFull
