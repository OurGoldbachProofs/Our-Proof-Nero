import Q484.Upper.TowerCard
import Q484.Upper.LatticeReindex
noncomputable section
namespace Q484.Upper
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β Ξ ι : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype ι]
    {N k m J : ℕ} [NeZero N]

local notation "W₀" => (α × β → JetIndex d J₀)
local notation "S₁" => (allSelections α (β × (Fin d)))
local notation "P₁" => ↥((fullSelectionIndices α (β × (Fin d)))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × (Fin d)))

open Q484.Stopping
variable (r₀ : (α → Fin d) ≃ ι) (Sg : AddSubgroup (ι → ZMod N))
    (s : Ξ → ℤ)
local notation "S" => (Sg.map (targetEquiv N r₀).toAddMonoidHom)
local notation "Λ" => (S : Set ((α → (Fin d)) → ZMod N))
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W₀ × I₁)

open Q484.Tensor Q484.Scales

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

variable (P₀ : (↥(allSelections α (β × Fin d)) → ZMod N) → Prop) [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
local notation "X₀" => (Subtype P₀ × ((T₁ × (α × β → G)) × W₀))

variable {K₀ : Type} [Field K₀] [NumberField K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix (Subtype P₀ × (((RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)) m J) × (α × β → G)) × (α × β → JetIndex d J₀))) (Subtype P₀ × (((RetainedBox (collapsedFull ↥((fullSelectionIndices α (β × Fin d))ᶜ) (α → β)) m J) × (α × β → G)) × (α × β → JetIndex d J₀))) K₀)
    (letter : Ξ → (Fin k → ℤ) ⊕ Finset (Fin k)) (admissible : Ξ → Prop)
    (M₀ : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ)
    (e : Fin k ≃ α × β × Fin d) (B R : ℕ) (tol : ℝ)

def TowerFiber : Prop :=
    ∀ {n₀ : ℕ} {q : Fin n₀ → ℕ} [∀ i, NeZero (N*q i)] (A' : Matrix ι (Fin n₀) ℤ),
    let A₀ := A'.submatrix r₀ id
    let D := Fin (Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype)))
    ∀     (B' : Matrix (Fin n₀) ι ℤ) {b : ℕ}
    (hsplit : B' * A' = 1) (hindex : Sg.index = m)
    (hfreq : FrequencyBudget Sg (ColumnMap N A').range b)
    (hq₀ : ∀ i, 0 < q i)
    (a₁ : Fin n₀) (u : ↥F₁ → Fin n₀ → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a₁ then tileRows (Sg ⊔ (ColumnMap N A').range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (Sg ⊔ (ColumnMap N A').range).index q a₁,
      ‖gridLabelB F₁ u j x‖ + ((gridFrequencySet N (Sg ⊔ (ColumnMap N A').range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥F₁ → D) × (((P₁ → ZMod N) × W₀) × (Fin k → Fin N))) (j₀ : ↥F₁)
    (hu : ∀ j, u j = u j₀)
    (D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (H δ : ℝ)
    (hcost : ∀ g, ‖globalFullTransform M₀ h g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (Sg ⊔ (ColumnMap N A').range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    {R₀ z : ℝ} (hJ₀ : 0 < J₀) (hB : 1 ≤ B) (hBN : B ≤ N)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (hpos : 0 < d)
    {b₁ H₁ v a : ℝ} (hb₁ : 1 ≤ b₁) (hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁)
    (hD : ∀ t i j, ‖D' t i j‖ ≤ b₁) (hH₁ : 0 ≤ H₁)
    (hroot : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hv₁ : (Fintype.card X₀:ℝ) * (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) *
      globalProperEntryBound α β d m J b₁) ≤ v)
    (ha₁ : (Fintype.card X₀:ℝ) * (globalProperEntryBound α β d m J b₁ *
      simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ a)
    (hsize : 4*R^3*Fintype.card (α × β)*d*(J+(F₁).card*(m-1)) ≤ J₀)
    (hR₀ : 12 ≤ R₀) (hz : 0 ≤ z) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X₀ : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    {n k₁ D₁ : ℕ} (enum : Fin n ≃ ι) (hα : Fintype.card α = k₁)
    (a₀ C₁ η z₁ : ℝ) (hq : q = sideMultiplier (fun j => ‖fun t => A' (enum t) j‖) D₁ (2*a₀*k₁) η)
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    {T : Type} (encode : T → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (henc : ∀ t l, boundedLetter m l → admissible (encode t l))
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) (ht : 12 ≤ R₀^z)
    (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol),
    ∃ (q₀ : Fin n₀ → ℕ) (hq₀ : ∀ i, NeZero (N * q₀ i)),
    letI := hq₀
    ∃ (w : CosetInputs Ξ X₀ D ↥S₁ ((P₁ → ZMod N) × W₀) k m J (Sg ⊔ (ColumnMap N A').range).index N F₁ q₀) (err : ℕ),
    ∃ (lengths : Fin k₁ → ℕ) (widths : ↥F₁ → Fin n₀ → ℕ) (P : ℝ),
    q₀ = sideMultiplier (fun j => ‖fun t => A' (enum t) j‖) D₁ (2*a₀*k₁) η ∧
    (∀ l mask i p g, (w.x l mask i p g).natAbs ≤ ∏ t, lengths t) ∧
    (∀ p g j i, (w.Δ p g j i).natAbs ≤ widths j i) ∧
    (∀ t, (lengths t:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁) ∧
    (∀ j i, (widths j i:ℝ) ≤ ‖fun t => A' (enum t) i‖) ∧
    0 ≤ P ∧ (∀ p g j, j ∈ F₁ᶜ → ‖w.proper p g j‖ ≤ P) ∧
    (∀ p g x, (w.scalar p g x).re = 0) ∧
    P ≤ (2:ℝ)^(R₀^z₁) ∧
    w.L₀ ≤ 2^(m^4) ∧ (2:ℝ)^(-(m:ℝ)^4)/3 ≤ w.ε ∧
    w.a₁ ≤ 2^(m^4) ∧ w.b₁ ≤ 2^(m^4) ∧
    (∀ t l, boundedLetter m l → let j := encode t l
      ∃ L E : Matrix X₀ X₀ ℂ, (Z j).map τ = w.U₀ j + L + E ∧
      L.rank ≤ err ∧ (∀ i y, ‖w.U₀ j i y‖ ≤ (2:ℝ)^((m:ℝ)*R₀^(2*(z+1)+1))) ∧
      ∀ i y, ‖E i y‖ ≤ tol + tol) ∧ (err:ℝ)*R₀^3 ≤ Fintype.card X₀

theorem towerFiber_of_letters
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* K₀ˣ) (hχ : ∀ r, Function.Injective (χ r))
    (p : Subtype P₀ ≃ Y₁) (κ : (ZMod N)ˣ) (g : Matrix (Fin d) (Fin d) (ZMod N))
    (hp : ∀ l, (p l).val = globalRelabel κ g l.val)
    (ζ : K₀) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (Q : α × β → G → Fin d → ZMod N)
    (hQ : ∀ r a j, ∑ i, qG r a i * g i j = (κ : ZMod N) * Q r a j)
    (hqmul : ∀ r a c, qG r (a * c) = qG r a + qG r c)
    (hχmul : ∀ r a c, χ r (a * c) = χ r a * χ r c)
    (w : ↥S₁ → P₁ ⊕ (α → β) → K₀)
    (hwτ : ∀ c j, τ (w c j) = expandMatrix (fullSelectionIndices α (β × Fin d))
      (fullDirectionMatrix β h) c j)
    (den : ℕ) (hden : ∀ i j, (den : K₀) * w i j ∈ (integralClosure ℤ K₀).toSubring)
    {bound : ℝ} (hbound : 0 ≤ bound) (hall : ∀ ψ : K₀ →+* ℂ, ∀ i j, ‖ψ (w i j)‖ ≤ bound)
    (bad : ℕ) (hbad : bad * R^8 ≤ Fintype.card G)
    (hrank : 4 * R^3 * Fintype.card (α × β) ≤ R^8)
    {B₂ ε₂ : ℝ} (hB₂ : 0 ≤ B₂) (hε₂ : 0 ≤ ε₂)
    (hδ₂ : (Fintype.card (α × β) : ℝ) * ε₂ * (B₂ + ε₂)^(Fintype.card (α × β) - 1) ≤ tol)
    (left : ∀ l, admissible l → ∀ f, letter l = Sum.inl f →
      let P := globalShiftIdeal τ J₀ χ qG hqG (fun t => M₀ t.1) e f
      2 * R^3 * (5 * ∑ i, (f i).natAbs) ≤ B ∧ (∀ a i j, ‖P a i j‖ ≤ B₂) ∧
      ∃ Z₀ : α × β → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K₀,
      Z l = globalBlocks (fun _ : Subtype P₀ => globalShiftJointField T₁ Z₀) ∧
      ∀ a, ∃ L E : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
        (Z₀ a).map τ = P a + L + E ∧ L.rank ≤ bad * (jetIndices d J₀).card ∧ ∀ i j, ‖E i j‖ ≤ ε₂)
    (right : ∀ l, admissible l → ∀ mask, letter l = Sum.inr mask →
      (s l = 1 ∨ s l = -1) ∧ Z l = globalBlocks (fun x : Subtype P₀ =>
      globalJet F₁ m J J₀ (fun i j => (s l : K₀) * w i j) χ (ζ ^ s l) Q x.val)) :
    TowerFiber (k := k) (m := m) (J := J) (J₀ := J₀) (G := G) r₀ Sg s P₀ τ Z admissible M₀ h B R tol := by
  intro n₀ q hqN A' A₀ D B' b hsplit hindex hfreq hq₀ a₁ u M hw ε hε L hL hlimit p₀ j₀
    hu D' hDM H δ hcost htarget hδ R₀ z hJ₀ hB hBN hP hR hJ hd budget hpos' b₁ H₁ v a hb₁ hM hD hH₁ hroot hv₁ ha₁
    hsize hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf hB' n k₁ D₁ enum hα a₀ C₁ η z₁ hq hside
    T encode henc hm hpoly hl he l₀ hsign hr ht htol hscale
  have hcard : Fintype.card Ω₂ = Fintype.card X₀ :=
    towerCard (T := T₁) (I := α × β) (G := G) (J := JetIndex d J₀) p
  rw [← hcard] at hv₁ ha₁
  exact latticeReindex (G := G) (J₀ := J₀) (q := q) r₀ Sg A' s P₀ τ Z
    B' hsplit hindex hfreq hq₀ a₁ u M hw ε hε L hL hlimit p₀ j₀
    letter hu M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hBN hP R hR hJ hd budget
    qG hqG χ hχ p κ g hp ζ hζ hpos' Q hQ hqmul hχmul w hwτ den hden hbound hall
    hb₁ hM hD hH₁ hroot hv₁ ha₁ hsize admissible hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf hB'
    enum hα a₀ C₁ η z₁ hq hside encode henc hm hpoly hl he l₀ hsign hr ht tol htol hscale
    bad hbad hrank hB₂ hε₂ hδ₂ left right
end Q484.Upper
