import Q484.TraceNext.LocalBoxes
import Q484.TraceNext.Reindex
import Q484.TraceNext.Origin
import Q484.TraceNext.ShiftBoxes
import Q484.Smooth.GlobalBoxesBound
noncomputable section
namespace Q484.TraceNext
open Q484.Upper
variable {Pwide : ℝ}
open Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 15000000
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

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]
local notation "I₂" => (α × β → JetIndex d J₀ × G)
local notation "Ω₂" => (T₁ × Y₁ × I₂)

theorem actualBoxes (Z : Ξ → Matrix X X ℂ)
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
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖globalFullTransform M₀ h g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    {R₀ z : ℝ} (e : Fin k ≃ α × β × Fin d) (hJ₀ : 0 < J₀) (B : ℕ) (hB : 1 ≤ B)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (U : Matrix X Ω₂ ℂ) (V₀ : Matrix Ω₂ X ℂ) (hUV : U * V₀ = 1) (hVU : V₀ * U = 1)
    {b₁ u₁ v₁ v a : ℝ} (hb₁ : 0 ≤ b₁) (hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁)
    (hD : ∀ t i j, ‖D' t i j‖ ≤ b₁) (hU : ∀ i j, ‖U i j‖ ≤ u₁) (hV₀ : ∀ i j, ‖V₀ i j‖ ≤ v₁)
    (hv₁ : (Fintype.card Ω₂:ℝ) * (u₁ * globalProperEntryBound α β d m J b₁) ≤ v)
    (ha₁ : (Fintype.card Ω₂:ℝ) * (globalProperEntryBound α β d m J b₁ * v₁) ≤ a)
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
    (hm : 4 ≤ m) (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (hr : R₀ ≤ R) (ht : 12 ≤ R₀^z)
    (tol : ℝ) (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : (m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z))
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l))
    (left : ∀ l f, letter l = Sum.inl f →
      let g := (jetBoxEquiv qG hqG e J₀).symm
      ∃ L E₀ : Matrix X X ℂ, Z l - U * registerShift T₁
        (registerShift Y₁ ((mat l).submatrix g g)) * V₀ = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol)
    (right : ∀ l mask, letter l = Sum.inr mask →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      let T₀ := Matrix.blockDiagonal (fun x : Y₁ × I₂ =>
        globalJetIdeal (RingHom.id ℂ) F₁ m J J₀ ((s l : ℂ) • E)
          (ZMod.stdAddChar (1 : ZMod N) ^ s l) (fun t => M₀ t.1) qG x.1.val x.2)
      ∃ L E₀ : Matrix X X ℂ, Z l - U * T₀ * V₀ = L + E₀ ∧
      4 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol) :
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
    (∀ j,
      ∃ L E : Matrix X X ℂ, Z j = w.U₀ j + L + E ∧
      L.rank ≤ err ∧ (∀ i y, ‖w.U₀ j i y‖ ≤ (2:ℝ)^(Pwide*R₀^(2*(z+1)+1))) ∧
      ∀ i y, ‖E i y‖ ≤ tol + tol) ∧ (err:ℝ)*R₀^3 ≤ Fintype.card X ∧
    (∀ l T, w.letter l = Sum.inl T → ∀ i j, ‖T i j‖ ≤ 2^(Pwide*R₀^z)) := by
  obtain ⟨origin,offset,hsupp,hρ,hd₀,hsum⟩ := jetCornerData e cell B mat hdiam hcell
  have hbase : (1:ℝ) ≤ (N:ℝ)*J₀ := by
    exact_mod_cast (show 1 ≤ N * J₀ from Nat.mul_pos (NeZero.pos N) hJ₀)
  let C := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => M₀ t.1))))
  let D₂ := Matrix.blockDiagonal (fun _ : Y₁ × I₂ =>
      retainedMatrix F₁ m J (subEnd (globalProper (α → β) (fun t : α × β => D' t.1))))
  let f := (Equiv.refl T₁).prodCongr ((Equiv.refl Y₁).prodCongr (jetBoxEquiv qG hqG e J₀))
  let V := (U * C).submatrix id f
  let A := (D₂ * V₀).submatrix f id
  let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
  obtain ⟨hc,hd₂,_⟩ := globalProper_blocks (I := Y₁ × I₂) (β := β) M₀ D' hDM h 0 0 0 m J hd
  have h₁ : (U*C)*(D₂*V₀) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, show C * D₂ = 1 from hc, Matrix.one_mul, hUV]
  have h₂ : (D₂*V₀)*(U*C) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V₀, hVU, Matrix.one_mul]
    exact hd₂
  obtain ⟨hVA,hAV,_⟩ := globalReorder f (U*C) (D₂*V₀) h₁ h₂ 0 (0 : Matrix Ω₁ Ω₁ ℂ) rfl
  obtain ⟨hV,hA⟩ := fullJetLift_boxes_bound qG hqG e (allowedLabels β Λ) M₀ D' m J U V₀
    hb₁ hM hD hU hV₀
  refine localBoxes S A₀ s offset (RingHom.id ℂ) Z D₀ hsplit hindex hfreq cosets hq₀
    a₁ u M hw ε hε L hL hlimit p₀ j₀ letter hu (globalFullTransform M₀ h) H δ hcost htarget hδ
    origin mat hsupp hmat hletter R hR hJ hd budget hbase hρ V A hAV hVA
    (fun i j => (hV i j).trans hv₁) (fun i j => (hA i j).trans ha₁)
    hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf B hB hB' enum hα a₀ C₁ η z₁ hq hside
    hm hpoly hl he l₀ hd₀ hsign hr ht tol htol hscale ?_ ?_
  · intro l y hy
    obtain ⟨L₁,E₀,heq,hrank,hnoise⟩ := left l y hy
    refine ⟨L₁,E₀,?_,hrank,hnoise⟩
    have heq' : U * registerShift T₁ (registerShift Y₁
        ((mat l).submatrix (jetBoxEquiv qG hqG e J₀).symm (jetBoxEquiv qG hqG e J₀).symm)) * V₀ =
        V * registerShift T₁ (registerShift Y₁ (mat l)) * A :=
      shiftBoxes qG hqG e (allowedLabels β Λ) M₀ D' hDM h m J U V₀ hd (mat l)
    rw [← heq']
    exact heq
  intro l mask hmask
  obtain ⟨L₁,E₀,heq,hrank,hnoise⟩ := right l mask hmask
  have hF : (F₁).card = Fintype.card β ^ Fintype.card α := by
    simp [collapsedFull,Fintype.card_fun]
  have hbd : R ^ 18 * ((F₁ᶜ).card * ((F₁).card * m)) ≤ J := by rw [hF]; exact budget
  obtain ⟨P,hP₀,hprod,⟨L₂,E₂,hZ,hL₂,hE₂⟩,hP'⟩ :=
    reindexPhase qG hqG e origin (offset l) (hsum l) (allowedLabels β Λ)
      (s l) M₀ D' hDM h m J (Z l - E₀) U V₀ hUV hVU R₀ z 0 le_rfl hP R hJ hJ₀ hR hd hbd
      (by rw [sub_right_comm, heq, add_sub_cancel_right]; exact hrank)
  have hzero : E₂ = 0 := by
    ext i j : 1
    exact norm_le_zero_iff.mp (hE₂ i j)
  rw [hzero, add_zero, sub_right_comm] at hZ
  exact ⟨P,hP₀,hprod,⟨L₂,E₀,sub_eq_iff_eq_add.mp hZ,hL₂,hnoise⟩,hP'⟩

end Q484.TraceNext
