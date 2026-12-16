import Q484.Corners.SubboxSplit
noncomputable section
namespace Q484.Corners
open Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

variable {α β γ W Ξ X D : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D]
    {N n₀ k m J d₀ : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

local notation "S₁" => (allSelections α (β × γ))
local notation "P₁" => ↥((fullSelectionIndices α (β × γ))ᶜ)
local notation "F₁" => (collapsedFull P₁ (α → β))

local notation "G₁" => (α × (β × γ))

variable (u : CosetInputs Ξ X D ↥(allSelections α (β × γ)) ((↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N) × W) k m J d₀ N (collapsedFull ↥((fullSelectionIndices α (β × γ))ᶜ) (α → β)) q)
    (A₀ : Matrix (α → γ) (Fin n₀) ℤ) (res : D → (α → γ) → ZMod N) (s : Ξ → ℤ)
    (d : Ξ → W × (Fin k → Fin N) → (α × (β × γ)) → ℤ)

variable (Λ : Set ((α → γ) → ZMod N)) (label : u.Λ ≃ ↥Λ)
local notation "I₁" => (Fin k → Fin N)
local notation "Y₁" => (Subtype (allowedLabels β Λ))
local notation "T₁" => (RetainedBox F₁ m J)
local notation "Ω₁" => (T₁ × Y₁ × W × I₁)

private theorem twoRanks {r b n R : ℕ} (hR : 2 ≤ R)
    (hr : 2 * R^3 * r ≤ n) (hb : 2 * R^3 * b ≤ n) : r + b ≤ n / R^3 := by
  apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < R) 3)).mpr
  rw [Nat.add_mul, Nat.mul_comm r, Nat.mul_comm b]
  rw [Nat.mul_assoc] at hr hb
  omega

private theorem shiftRankBound {R n b N : ℕ} (hN : 0 < N) (hb : 2 * R^3 * b ≤ N) :
    2 * R^3 * (n * b / N) ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ hN
  rw [Nat.mul_assoc]
  calc
    _ ≤ 2 * R^3 * (n * b) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = n * (2 * R^3 * b) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hb

private theorem phaseRankBound {R : ℕ} (hR : 2 ≤ R) (n : ℕ) :
    2 * R^3 * (n / R^18) ≤ n := by
  have h : 2 * R^3 ≤ R^18 := by
    calc
      _ ≤ R * R^3 := Nat.mul_le_mul_right _ hR
      _ = R^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le n _)
theorem subbox_letter {K₀ : Type} [Field K₀] (τ : K₀ →+* ℂ) (Z : Ξ → Matrix X X K₀)
    (D₀ : Matrix (Fin n₀) (α → γ) ℤ) (hv : u.v₀ = fun _ t => ColumnMap N D₀ (label t).val)
    (hres : ∀ t, (label t).val - ColumnMap N A₀ (ColumnMap N D₀ (label t).val) = res (u.e t).1)
    (origin : W × I₁ → G₁ → ℤ) (side : ℕ) (hside : 0 < side) (hsN : side ≤ N)
    (ho : ∀ i j : W × I₁, i.1 = j.1 →
      (∀ r, (i.2 r).val / side = (j.2 r).val / side) → origin i = origin j) (h : Fin n₀ → ℂ)
    (hu : ∀ j, u.B₀ j = h) (R : ℕ) (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    {U H : ℝ} (hU : 1 ≤ U) (hρ : ∀ i x, ‖(origin i x : ℂ)‖ ≤ U)
    (hh : ∀ g, ‖∑ i, (A₀ g i : ℂ) * h i‖ ≤ H)
    (V : Matrix X Ω₁ ℂ) (A : Matrix Ω₁ X ℂ) (hAV : A * V = 1) (hVA : V * A = 1)
    {v a : ℝ} (hV : ∀ i j, ‖V i j‖ ≤ v) (hA : ∀ i j, ‖A i j‖ ≤ a) (admissible : Ξ → Prop) (tol : ℝ) (htol : 0 ≤ tol) :
    let b := matchingEquiv β Λ label W
    let E := fun (f : (α → γ) → ℂ) => expandMatrix (fullSelectionIndices α (β × γ))
      (fullDirectionMatrix β f)
    let ρ := fun (p : W × I₁) j => (origin p j : ℂ)
    let r := fun (p : W × I₁) j => (origin p j : ZMod N)
    let K := J + (F₁).card * (m-1)
    let bound := cornerEntryBound α β γ m J U H
    (∀ l, admissible l → ∀ f, u.letter l = Sum.inl f →
      ∃ o : W → Fin k → ℤ, Function.Injective (boxPosition (N := N) o) ∧
      2 * R^3 * (5 * ∑ i, (f i).natAbs) ≤ side ∧
      2 * R^3 * ((Z l).map τ - V * registerShift T₁
        (registerShift Y₁ (globalMatrix N o (-f) 1)) * A).rank ≤ Fintype.card X) →
    (∀ l, admissible l → ∀ mask, u.letter l = Sum.inr mask →
    let Δ := fun i j => (d l i j : ℂ)
    let δ := fun i j => (d l i j : ZMod N)
    let χ := fun (_ : W × I₁) (x : ZMod N) (j : ℕ) =>
      ZMod.stdAddChar x ^ (s l) * expWeight j * (s l : ℂ)^j
    let M := fun f => Matrix.blockDiagonal (fun i : Y₁ × W × I₁ => retainedMatrix F₁ m J (polyMul
      (phaseCoupling K (scalarWeights S₁ (allowedLabels β Λ) χ (r + δ) i)
        (phase S₁ (rowForm (E f)) ((ρ + Δ) i.2)))))
    ∃ (h' : (α → γ) → ℂ) (P ε : ℝ), 0 ≤ P ∧ 1 ≤ H ∧ 0 ≤ ε ∧
    (∀ i (q : ↥S₁), ‖∏ j ∈ q.val, (ρ + Δ) i j‖ ≤ P) ∧
    (∀ g, ‖h' g‖ ≤ H) ∧
    (∀ g, ‖h' g - ∑ i, (A₀ g i : ℂ) * h i‖ ≤ ε) ∧
    2 * R^3 * ((Z l).map τ - V * M h' * A).rank ≤ Fintype.card X ∧
    let L := max 1 (‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * H)))
    let η := ‖(s l : ℂ)‖ * (Fintype.card ↥S₁ * (P * ε))
    (Fintype.card Ω₁ : ℝ)^2 * v * a *
      (1 * K * (max 1 ((Fintype.card (P₁ ⊕ (α → β)) : ℝ) * L))^K * η) ≤ tol) →
    ∃ (C D' : Matrix Ω₁ Ω₁ ℂ) (cd : C * D' = 1) (dc : D' * C = 1)
      (cl : ∀ i j, ‖C i j‖ ≤ bound) (dl : ∀ i j, ‖D' i j‖ ≤ bound),
    let t := installCosetBasis u b V A C D' hAV hVA dc cd hV hA cl dl
    let w := installLattice t A₀ res s d
    ∀ l, admissible l → ∃ L E₀ : Matrix X X ℂ, (Z l).map τ = w.U₀ l + L + E₀ ∧
      L.rank ≤ Fintype.card X / R^3 ∧ ∀ i j, ‖E₀ i j‖ ≤ tol := by
  intro b E ρ r K bound left right
  obtain ⟨C,D',cd,dc,cl,dl,hs,hr⟩ := subbox_split u A₀ res s d Λ label τ Z D₀ hv hres origin side hside hsN ho h
    hu R (by omega) hJ hd budget hU hρ hh V A hAV hVA hV hA
  refine ⟨C,D',cd,dc,cl,dl,?_⟩
  intro t w l hl
  cases heq : u.letter l with
  | inl f =>
    obtain ⟨o,ho,hf,hz⟩ := left l hl f heq
    let M := V * registerShift T₁ (registerShift Y₁ (globalMatrix N o (-f) 1)) * A
    have hb := (Nat.le_div_iff_mul_le hside).mpr (hs l f heq o ho)
    refine ⟨((Z l).map τ - M) + (M - w.U₀ l), 0, by abel, ?_, by intro i j; simpa using htol⟩
    exact (Q484.Tensor.rankSumBound _ _).trans
      ((Nat.add_le_add le_rfl hb).trans (twoRanks hR hz (shiftRankBound hside hf)))
  | inr mask =>
    obtain ⟨h',P,ε,hP,hH,hε,hp,hh',he,hz,ht⟩ := right l hl mask heq
    obtain ⟨L,E₀,hm,hl₀,he₀⟩ := hr l mask heq h' P ε _ hP hH hε hp hh' he le_rfl
    exact ⟨L,E₀,hm,hl₀.trans (twoRanks hR hz (phaseRankBound hR _)),
      fun i j => (he₀ i j).trans ht⟩

end Q484.Corners
