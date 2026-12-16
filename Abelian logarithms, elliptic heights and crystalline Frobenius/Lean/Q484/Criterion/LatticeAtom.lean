import Q484.Criterion.AtomCharacters
import Q484.Criterion.RegisterResidual
namespace Q484.Criterion
open Q484.Compression Q484.Corners Q484.Smooth Q484.Readout Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000

theorem latticeAtom {α β γ L D₀ : Type} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq (α → β)]
    {N w : ℕ} [NeZero N] (Λ : Set ((α → γ) → ZMod N))
    (p : ↥((fullSelectionIndices α (β × γ))ᶜ) → ZMod N)
    (l : (α → β) → ↥Λ) (label : L ≃ ↥Λ)
    (A : Matrix (α → γ) (Fin w) ℤ) (D : Matrix (Fin w) (α → γ) ℤ)
    (cosetLabel : L → D₀) (res : D₀ → (α → γ) → ZMod N)
    (hres : ∀ t, (label t).val - ColumnMap N A (ColumnMap N D (label t).val) = res (cosetLabel t))
    (r : α × (β × γ) → ℤ) (V : Fin w → ℂ) :
    let h := fun g => ∑ i, (A g i : ℂ) * V i
    let S := allSelections α (β × γ)
    let P := ↥((fullSelectionIndices α (β × γ))ᶜ)
    let F := collapsedFull P (α → β)
    let e := collapsedEquiv P (α → β)
    let δ := fun (a : ↥S) (j : ↥F) => Aᵀ *ᵥ fullDelta ℤ a (e j)
    let c := fun (a : ↥S) (d : ↥F → D₀) => Complex.log (ZMod.stdAddChar
      ((∑ q : P, properDelta (ZMod N) a q * p q) +
        ∑ j : ↥F, ∑ g, fullDelta (ZMod N) a (e j) g * res (d j) g))
    let L₀ := gridLabelA F (fun _ t => ColumnMap N D (label t).val)
    let t := fun j : ↥F => label.symm (l (e j))
    let B := gridLabelB F (fun _ => V)
    let proper := fun a : ↥S => Sum.elim (properDelta ℂ a) (fun _ : α → β => (0 : ℂ))
    let z := (∑ a, (productWeight r a : ℂ) • atomPhase F L₀ B (δ a) (proper a)
      (c a (cosetLabel ∘ t))) t
    Complex.exp z.1 = ZMod.stdAddChar (∑ q : ↥S,
        (∏ j ∈ q.val, (r j : ZMod N)) * joinAllowed β Λ p l q) ∧
      phaseLinear z.2 = phase S
        (rowForm (expandMatrix (fullSelectionIndices α (β × γ)) (fullDirectionMatrix β h)))
        (fun i => (r i : ℂ)) := by
  intro h S P F e δ c L₀ t B proper z
  let u := fun a : ↥S => ∑ q : P, properDelta (ZMod N) a q * p q
  let residual := fun (a : ↥S) (j : ↥F) =>
    ∑ g, fullDelta (ZMod N) a (e j) g * res (cosetLabel (t j)) g
  let part := fun (a : ↥S) (j : ↥F) =>
    ∑ i, (δ a j i : ZMod N) * ColumnMap N D (label (t j)).val i
  have hc (a : ↥S) : Complex.exp (c a (cosetLabel ∘ t)) =
      ZMod.stdAddChar (u a + ∑ j, residual a j) := by
    apply Complex.exp_log
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    exact Complex.exp_ne_zero _
  have ha (a : ↥S) (j : ↥F) : Complex.exp (L₀ j (t j) (δ a j)) = ZMod.stdAddChar (part a j) := by
    rw [show L₀ j (t j) = fourierLift (finitePairing (ColumnMap N D (label (t j)).val)) from rfl,
      fourierLift_exp, ← ZMod.toCircle_apply, ← ZMod.stdAddChar_apply] <;> rfl
  have hv (a : ↥S) (j : ↥F) : residual a j + part a j =
      ∑ g, fullDelta (ZMod N) a (e j) g * (l (e j)).val g := by
    have hcast (g) : (fullDelta ℤ a (e j) g : ZMod N) = fullDelta (ZMod N) a (e j) g := by
      by_cases hx : a = (fullPair (e j) g).val <;> simp [fullDelta,hx]
    have hh := registerResidual N A D (fullDelta ℤ a (e j)) (label (t j)).val
    rw [add_comm]
    unfold residual part δ
    rw [← hres]
    simp only [hcast] at hh
    refine hh.symm.trans ?_
    simp [t]
  constructor
  · have hs := atomScalar_sum F (productWeight r) L₀ B δ proper
      (fun a => c a (cosetLabel ∘ t)) t (fun a => u a + ∑ j, residual a j) part hc ha
    refine hs.trans ?_
    rw [joinAllowed_sum]
    apply congrArg (fun x : ZMod N => ZMod.stdAddChar x)
    simp only [smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    rw [add_assoc, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a j => productWeight r a • residual a j), ← Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · simp only [u, zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ => by rw [← Finset.sum_mul, productWeight_sum_proper]
    · refine Fintype.sum_equiv e _ _ ?_
      intro j
      rw [← Finset.sum_add_distrib]
      simp only [← smul_add, hv]
      simp only [zsmul_eq_mul, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => by rw [← Finset.sum_mul, productWeight_sum_full]
  · refine atom_vector (fun i => (r i : ℂ)) h (productWeight r) (fullDelta ℂ)
      (productWeight_sum_full r ℂ) L₀ B δ proper (fun a => c a (cosetLabel ∘ t)) t ?_ ?_
    · intro a f
      change (∑ i, (δ a (e.symm f) i : ℂ) * V i) = ∑ g, fullDelta ℂ a f g * h g
      simp only [δ, Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Int.cast_sum, Int.cast_mul, Finset.sum_mul, h, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by
        have hcast : (fullDelta ℤ a f g : ℂ) = fullDelta ℂ a f g := by simp [fullDelta,apply_ite]
        rw [hcast]
        ring
    · intro q
      exact productWeight_sum_proper r ℂ q

end Q484.Criterion
