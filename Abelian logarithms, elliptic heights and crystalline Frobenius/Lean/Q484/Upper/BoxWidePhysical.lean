import Q484.Upper.BoxWideNoisy
import Q484.Upper.SubboxOrigin
import Q484.Upper.SubboxProduct
noncomputable section
namespace Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1150000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ X D : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

variable (S : AddSubgroup ((α → (Fin d)) → ZMod N))
    (A₀ : Matrix (α → (Fin d)) (Fin n₀) ℤ) (s : Ξ → ℤ)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

theorem boxWidePhysical {K₀ : Type} [Field K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix X X K₀)
    (D₀ : Matrix (Fin n₀) (α → (Fin d)) ℤ) {b : ℕ}
    (hsplit : Function.LeftInverse (ColumnMap N D₀) (ColumnMap N A₀))
    (hindex : S.index = m) (hfreq : FrequencyBudget S (ColumnMap N A₀).range b)

    (cosets : (S ⧸ ((S ⊓ (ColumnMap N A₀).range).comap S.subtype)) ≃ D)
    (hq₀ : ∀ i, 0 < q i)
    (a₁ : Fin n₀) (u : ↥F₁ → Fin n₀ → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a₁ then tileRows (S ⊔ (ColumnMap N A₀).range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁,
      ‖gridLabelB F₁ u j x‖ + ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥F₁ → D) × (((P₁ → ZMod N) × W₀) × (Fin k → Fin N))) (j₀ : ↥F₁)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (target : (α → (Fin d)) → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖target g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    {R₀ z : ℝ} (e : Fin k ≃ α × β × Fin d) (hJ₀ : 0 < J₀) (B : ℕ) (hB : 1 ≤ B) (hBN : B ≤ N)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) (admissible : Ξ → Prop)
    (hR₀ : 12 ≤ R₀) (hz : 0 ≤ z) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    {n k₁ D₁ : ℕ} (enum : Fin n ≃ (α → (Fin d))) (hα : Fintype.card α = k₁)
    (a₀ C₁ η z₁ : ℝ) (hq : q = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η)
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    {T : Type} (encode : T → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (henc : ∀ t l, boundedLetter m l → admissible (encode t l))
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) (ht : 12 ≤ R₀^z)
    (tol : ℝ) (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol) :
    let E := fun (f : (α → (Fin d)) → ℂ) => expandMatrix (fullSelectionIndices α (β × (Fin d)))
      (fullDirectionMatrix β f)
    let ρ := fun (p : W₀ × I₁) j => (subboxOrigin e B p j : ℂ)
    let r := fun (p : W₀ × I₁) j => (subboxOrigin e B p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    ∀ (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ),
    (∀ l i j, mat l i j ≠ 0 → subboxOrigin e B i = subboxOrigin e B j) →
    ((m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z)) →
    (∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ L E₀ : Matrix X X ℂ, (Z l).map τ - V * registerShift T₁
        (registerShift Y₁ (mat l)) * A = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) →
    (∀ l, admissible l → ∀ mask, letter l = Sum.inr mask →
    let Δ := fun (i : W₀ × I₁) j => (subboxOffset e B i j : ℂ)
    let δ := fun (i : W₀ × I₁) j => (subboxOffset e B i j : ZMod N)
    let χ := fun (_ : W₀ × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := fun f => Matrix.blockDiagonal (fun i : Y₁ × W₀ × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm (E f)) ((ρ + Δ) i.2)))))
    2 * R^3 * ((Z l).map τ - V * M target * A).rank ≤ Fintype.card X) →
    ∃ (q₀ : Fin n₀ → ℕ) (hq₀ : ∀ i, NeZero (N * q₀ i)),
    letI := hq₀
    ∃ (w : BoxInputs Ξ X D ↥S₁ ((P₁ → ZMod N) × W₀) k m J (S ⊔ (ColumnMap N A₀).range).index N F₁ q₀) (err : ℕ),
    ∃ (lengths : Fin k₁ → ℕ) (widths : ↥F₁ → Fin n₀ → ℕ) (P : ℝ),
    q₀ = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η ∧
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ ∏ t, lengths t) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ widths j i) ∧
    (∀ t, (lengths t:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁) ∧
    (∀ j i, (widths j i:ℝ) ≤ ‖fun t => A₀ (enum t) i‖) ∧
    0 ≤ P ∧ (∀ p g j, j ∈ F₁ᶜ → ‖w.proper p g j‖ ≤ P) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    P ≤ (2:ℝ)^(R₀^z₁) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (∀ t l, boundedLetter m l → let j := encode t l
      ∃ L E : Matrix X X ℂ, (Z j).map τ = w.U₀ j + L + E ∧
      L.rank ≤ err ∧ (∀ i y, ‖w.U₀ j i y‖ ≤ (2:ℝ)^(Pwide*R₀^(2*(z+1)+1))) ∧
      ∀ i y, ‖E i y‖ ≤ tol + tol) ∧ (err:ℝ)*R₀^3 ≤ Fintype.card X ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z)) := by
  intro E ρ r K mat hsupp hmat left right
  let letters := fun l => Sum.map (fun _ => boxRegister (P₁ → ZMod N) (mat l)) id (letter l)
  have hlMat : ∀ l f, letters l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l) := by
    intro l f he
    unfold letters at he
    cases h : letter l <;> simp [h] at he
    exact he.symm
  have hU : 1 ≤ (N:ℝ)*J₀ := by
    exact_mod_cast (show 1 ≤ N*J₀ from Nat.mul_pos (NeZero.pos N) hJ₀)
  refine boxWideNoisy (γ := Fin d) (W := W₀) (m := m) (J := J) (k := k) (q := q) S A₀ s (fun _ => subboxOffset e B) τ Z D₀ hsplit hindex hfreq cosets hq₀
    a₁ u M hw ε hε L hL hlimit p₀ j₀ letters hu target H δ hcost htarget hδ (subboxOrigin e B) mat hsupp hmat hlMat R hR hJ hd budget hU (subboxOrigin_bound e B) V A hAV hVA hV hA
    admissible hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf B hB hB' enum hα a₀ C₁ η z₁ hq hside
    encode henc hm hpoly hl he l₀ (fun _ i j => (subboxOffset_bound e B hB i j).le) hsign
    hr ht tol htol hscale ?_ ?_
  · intro l hl' f heq
    unfold letters at heq
    cases he : letter l with
    | inl f₀ => exact left l hl' f₀ he
    | inr mask => simp [he] at heq
  intro l hl' mask heq
  have he : letter l = Sum.inr mask := by
    unfold letters at heq
    cases h : letter l <;> simp [h] at heq ⊢
    exact heq
  exact ⟨((N:ℝ)*J₀)^Fintype.card α,pow_nonneg (zero_le_one.trans hU) _,
    fun i p => subboxProduct e B (NeZero.pos N) hJ₀ i p,right l hl' mask he,hP⟩

end Q484.Upper


