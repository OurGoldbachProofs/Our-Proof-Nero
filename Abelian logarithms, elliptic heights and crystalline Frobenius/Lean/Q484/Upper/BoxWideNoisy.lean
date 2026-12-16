import Q484.Upper.CleanShift
import Q484.Upper.BoxWideCoordinates
import Q484.Upper.BoxSeed
import Q484.Upper.BoxWideTolerance
import Q484.Upper.SubboxSelected
import Q484.Upper.PhasePerturbFinal
import Q484.Upper.SubboxCoordinates
import Q484.Scales.CoordinateSide
import Q484.Upper.InstalledCoordinates
noncomputable section
namespace Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

private theorem cleanBoxShift {Ξ X Y Z : Type} [Fintype X]
    (letter : Ξ → Y ⊕ Z) (adm : Ξ → Prop)
    (M : Ξ → Matrix X X ℂ) (T : Ξ → Matrix X X ℂ) (k : ℕ) (tol : ℝ) (ht : 0 ≤ tol)
    (left : ∀ l, adm l → ∀ f, letter l = Sum.inl f →
      ∃ L E : Matrix X X ℂ, M l - T l = L + E ∧
        k * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E i j‖ ≤ tol) :
    ∃ Z' : Ξ → Matrix X X ℂ, (∀ l i j, ‖(M l - Z' l) i j‖ ≤ tol) ∧
      (∀ l, adm l → ∀ f, letter l = Sum.inl f →
        k * (Z' l - T l).rank ≤ Fintype.card X) ∧
      (∀ l z, letter l = Sum.inr z → Z' l = M l) := by
  classical
  have aux (l : Ξ) : ∃ P : Matrix X X ℂ, (∀ i j, ‖(M l - P) i j‖ ≤ tol) ∧
      (adm l → ∀ f, letter l = Sum.inl f →
        k * (P - T l).rank ≤ Fintype.card X) ∧
      (∀ z, letter l = Sum.inr z → P = M l) := by
    by_cases h : adm l
    · cases he : letter l with
      | inl f =>
        obtain ⟨L,E,heq,hr,hE⟩ := left l h f he
        refine ⟨M l - E,by simpa using hE,?_,by simp⟩
        intro _ f' hf
        cases hf
        rw [show M l - E - T l = L by rw [sub_right_comm,heq]; abel]
        exact hr
      | inr z => exact ⟨M l,by intro i j; simpa using ht,by simp,by simp⟩
    · exact ⟨M l,by intro i j; simpa using ht,by simp [h],by simp⟩
  choose P hp hl hr using aux
  exact ⟨P,hp,hl,hr⟩



variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × γ))

variable (S : AddSubgroup ((α → γ) → ZMod N))
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)
local notation "Λ" => (S : Set ((α → γ) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

open Q484.Tensor Q484.Scales

theorem boxWideNoisy {K₀ : Type} [Field K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix X X K₀)
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) {b : ℕ}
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
    (p₀ : (↥F₁ → D) × (((P₁ → ZMod N) × W) × (Fin k → Fin N))) (j₀ : ↥F₁)
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W) × I₁) (((P₁ → ZMod N) × W) × I₁) ℂ ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (target : (α → γ) → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖target g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖target g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    {R₀ z : ℝ} (origin : W × I₁ → G₁ → ℤ)
    (mat : Ξ → Matrix (W × I₁) (W × I₁) ℂ)
    (hsupp : ∀ l i j, mat l i j ≠ 0 → origin i = origin j)
    (hmat : (m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z))
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l))
    (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) (admissible : Ξ → Prop)
    (hR₀ : 12 ≤ R₀) (hz : 0 ≤ z) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β γ m J U H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β γ m J U H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (B : ℕ) (hB : 1 ≤ B) (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    {n k₁ D₁ : ℕ} (enum : Fin n ≃ (α → γ)) (hα : Fintype.card α = k₁)
    (a₀ C₁ η z₁ : ℝ) (hq : q = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η)
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    {T : Type} (encode : T → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (henc : ∀ t l, boundedLetter m l → admissible (encode t l))
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hd₀ : ∀ l i j, (d l i j).natAbs ≤ B) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) (ht : 12 ≤ R₀^z)
    (tol : ℝ) (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol) :
    let E := fun (f : (α → γ) → ℂ) => expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β f)
    let ρ := fun (p : W × I₁) j => (origin p j : ℂ)
    let r := fun (p : W × I₁) j => (origin p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    (∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      ∃ L E₀ : Matrix X X ℂ, (Z l).map τ - V * registerShift T₁
        (registerShift Y₁ (mat l)) * A = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) →
    (∀ l, admissible l → ∀ mask, letter l = Sum.inr mask →
    let Δ := fun i j => (d l i j : ℂ)
    let δ := fun i j => (d l i j : ZMod N)
    let χ := fun (_ : W × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := fun f => Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm (E f)) ((ρ + Δ) i.2)))))
    ∃ P : ℝ, 0 ≤ P ∧
    (∀ i (q : ↥S₁), ‖∏ j ∈ q.val, (ρ + Δ) i j‖ ≤ P) ∧
    2 * R^3 * ((Z l).map τ - V * M target * A).rank ≤ Fintype.card X ∧
    P ≤ (2:ℝ)^(R₀^z)) →
    ∃ (q₀ : Fin n₀ → ℕ) (hq₀ : ∀ i, NeZero (N * q₀ i)),
    letI := hq₀
    ∃ (w : BoxInputs Ξ X D ↥S₁ ((P₁ → ZMod N) × W) k m J (S ⊔ (ColumnMap N A₀).range).index N F₁ q₀) (err : ℕ),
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
  intro E ρ r K left right
  let shift := fun l => V * registerShift T₁ (registerShift Y₁ (mat l)) * A
  obtain ⟨Z',herr,hleft,hright⟩ := cleanBoxShift letter admissible (fun l => (Z l).map τ)
    shift (2*R^3) tol htol left
  have hid (l : Ξ) : (Z' l).map (RingHom.id ℂ) = Z' l := by rfl
  have result := boxWideCoordinates S A₀ s d (RingHom.id ℂ) Z' D₀ hsplit hindex hfreq cosets hq₀
    a₁ u M hw ε hε L hL hlimit p₀ j₀ letter hu target H δ hcost htarget hδ origin mat hsupp hmat
    hletter R hR hJ hd budget hU hρ V A hAV hVA hV hA admissible hR₀ hz hv₀ hb ha hX uv ub ua
    hs hκ hH hH' hj hf B hB hB' enum hα a₀ C₁ η z₁ hq hside encode henc hm hpoly hl he l₀ hd₀ hsign
    hr ht tol htol hscale (by
      intro l hl' f heq
      exact hleft l hl' f heq) (by
      intro l hl' mask heq
      rw [hid,hright l mask heq]
      exact right l hl' mask heq)
  obtain ⟨q₀,hq',w,err,lengths,widths,P,heq,hx,hΔ,hℓ,hw',hp,hp',hsc,hP,hL',hε',ha',hb',hspl,hcnt,hall⟩ := result
  letI := hq'
  refine ⟨q₀,hq',w,err,lengths,widths,P,heq,hx,hΔ,hℓ,hw',hp,hp',hsc,hP,hL',hε',ha',hb',?_,hcnt,hall⟩
  intro t l hl'
  let j := encode t l
  obtain ⟨L',E',hz',hr',hU',hE'⟩ := hspl t l hl'
  refine ⟨L',E'+((Z j).map τ - Z' j),?_,hr',hU',?_⟩
  · change Z' j = w.U₀ j + L' + E' at hz'
    change (Z j).map τ = w.U₀ j + L' + (E' + ((Z j).map τ - Z' j))
    rw [← add_assoc, ← hz']; abel
  · intro i y
    exact (norm_add_le _ _).trans (add_le_add (hE' i y) (herr j i y))

end Q484.Upper




