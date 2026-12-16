import Q484.Corners.Atoms
import Q484.Compression.AtomPhase
import Q484.Compression.CollapsedEquiv

noncomputable section
namespace Q484.Corners
open Q484.Compression
set_option synthInstance.maxSize 4096
variable {N : ℕ} [NeZero N]

private theorem exp_char_sum {J : Type*} [Fintype J] (z : J → ℂ) (x : J → ZMod N)
    (h : ∀ j, Complex.exp (z j) = ZMod.stdAddChar (x j)) :
    Complex.exp (∑ j, z j) = ZMod.stdAddChar (∑ j, x j) := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Complex.exp_add,
      AddChar.map_add_eq_mul, h, ih]

variable {σ κ τ L : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
    (full : Finset σ) (w : κ → ℤ)
    (A : ↥full → L → ((τ → ℤ) →+ ℂ)) (B : ↥full → ((τ → ℤ) →+ ℂ))
    (δ : κ → ↥full → τ → ℤ) (proper : κ → σ → ℂ) (c : κ → ℂ)
    (t : ↥full → L) (u : κ → ZMod N) (v : κ → ↥full → ZMod N)

theorem atomScalar_sum
    (hc : ∀ a, Complex.exp (c a) = ZMod.stdAddChar (u a))
    (ha : ∀ a j, Complex.exp (A j (t j) (δ a j)) = ZMod.stdAddChar (v a j)) :
    Complex.exp (((∑ a, (w a : ℂ) • atomPhase full A B (δ a) (proper a) (c a)) t).1) =
      ZMod.stdAddChar ((∑ a, w a • u a) + ∑ j, ∑ a, w a • v a j) := by
  rw [Finset.sum_apply, Prod.fst_sum, Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply exp_char_sum
  intro a
  change Complex.exp ((w a : ℂ) * (c a + ∑ j, A j (t j) (δ a j))) =
    ZMod.stdAddChar (w a • u a + ∑ j, w a • v a j)
  rw [← Finset.smul_sum, ← smul_add, AddChar.map_zsmul_eq_zpow, Complex.exp_int_mul,
    Complex.exp_add, hc, AddChar.map_add_eq_mul,
    exp_char_sum (fun j => A j (t j) (δ a j)) (v a) (ha a)]

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ)

theorem atomScalar_joinAllowed (e : ↥full ≃ (α → β)) (r : α × (β × γ) → ZMod N)
    (hc : ∀ a, Complex.exp (c a) = ZMod.stdAddChar (u a))
    (ha : ∀ a j, Complex.exp (A j (t j) (δ a j)) = ZMod.stdAddChar (v a j))
    (hu : (∑ a, w a • u a) =
      ∑ q : ↥((fullSelectionIndices α (β × γ))ᶜ), (∏ j ∈ q.val.val, r j) * p q)
    (hv : ∀ j, (∑ a, w a • v a j) =
      ∑ g : α → γ, (∏ b, r (b,e j b,g b)) * (l (e j)).val g) :
    Complex.exp (((∑ a, (w a : ℂ) • atomPhase full A B (δ a) (proper a) (c a)) t).1) =
      ZMod.stdAddChar (∑ q : ↥(allSelections α (β × γ)),
        (∏ j ∈ q.val, r j) * joinAllowed β Λ p l q) := by
  rw [atomScalar_sum full w A B δ proper c t u v hc ha, joinAllowed_sum, hu]
  exact congrArg (fun z => ZMod.stdAddChar
    ((∑ q : ↥((fullSelectionIndices α (β × γ))ᶜ), (∏ j ∈ q.val.val, r j) * p q) + z))
    (Fintype.sum_equiv e _ _ hv)

end Q484.Corners
