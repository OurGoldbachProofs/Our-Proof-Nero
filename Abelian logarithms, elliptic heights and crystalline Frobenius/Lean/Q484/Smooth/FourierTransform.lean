import Q484.Smooth.GlobalShiftIdeal
import Q484.Smooth.FourierTensor
import Q484.Smooth.FourierRegister

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Arch
open scoped Kronecker
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5800000

variable {α β G K : Type} [Group G] [Fintype G] [DecidableEq G] [Field K]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d N k : ℕ} [NeZero N] (τ : K →+* ℂ) (J : ℕ)
    (χ : α × β → G → G →* Kˣ) (q : α × β → G → Fin d → ZMod N)
    (hq : ∀ r, Function.Bijective (q r)) (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (e : Fin k ≃ α × β × Fin d)

theorem fourierTransform_inside (u : Fin k → ℤ)
    (hqmul : ∀ r a b, q r (a * b) = q r a + q r b)
    (hχ : ∀ r a b, χ r (a * b) = χ r a * χ r b)
    (i : α × β → JetIndex d J × G) (w : α × β → JetIndex d J)
    (x : Fin k → Fin N) (hx : x ∉ crossingRows N (-u)) :
    let U := fun r => simplexSampleU τ (χ r) J (M r) (q r)
    let fr := jetBoxEquiv q hq e J
    (jointMatrix (globalShiftIdeal τ J χ q hq M e u) * jointMatrix U) i (fr (w,x)) =
      jointMatrix U i (fr (w,shiftLetters N (-u) x)) := by
  intro U fr
  have hf := globalShiftInside q hq e u w x hx
  unfold jointMatrix
  rw [piMatrix_mul, piMatrix_apply, piMatrix_apply]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact globalShiftLetter_column τ (χ r) J (M r) (q r) _ _ (fr (w,x) r)
    (fr (w,shiftLetters N (-u) x) r)
    (simplexP_shift τ (χ r) (q r) (hq r) (hqmul r) (hχ r)
      (globalShiftResidue q e u hf r)) (globalShiftNode q e u M hf r) (i r)

def fourierTransformShift {L : ℕ} (a : α × β → ↥(retainedModes d L)) (j : Fin k) : ℤ :=
  -((a ((e j).1,(e j).2.1)).val (e j).2.2)

theorem fourierTransform_relabel {Λ Λ₀ : Type} [Fintype Λ] [DecidableEq Λ]
    [Fintype Λ₀] [DecidableEq Λ₀] (p : Λ₀ ≃ Λ) (T : Type) [Fintype T] [DecidableEq T]
    (hqmul : ∀ r a b, q r (a * b) = q r a + q r b)
    (hχ : ∀ r a b, χ r (a * b) = χ r a * χ r b)
    (L : ℕ) (c : α × β → (Fin d → ℤ) → ℂ)
    (i : Λ₀ × ((T × (α × β → G)) × (α × β → JetIndex d J))) (t : T) (y : Λ)
    (w : α × β → JetIndex d J) (x : Fin k → Fin N)
    (hx : ∀ a : α × β → ↥(retainedModes d L), x ∉ crossingRows N (-(fourierTransformShift e a))) :
    let P := fun r => fourierRegister τ J (χ r) (q r) (hq r) (M r) L (c r)
    let f := p.prodCongr (Equiv.refl ((T × (α × β → G)) × (α × β → JetIndex d J)))
    let U := globalBlocksC Λ (multiJointC T (fun r => simplexSampleU τ (χ r) J (M r) (q r)))
    (globalBlocks (fun _ : Λ₀ => globalShiftJoint T P) * U.submatrix f id)
      i (t,y,jetBoxEquiv q hq e J (w,x)) =
      ∑ a : α × β → ↥(retainedModes d L), (∏ r, c r (a r).val) *
        U (f i) (t,y,jetBoxEquiv q hq e J (w,shiftLetters N (-(fourierTransformShift e a)) x)) := by
  intro P f U
  let Z := fun a : α × β → ↥(retainedModes d L) =>
    globalShiftIdeal τ J χ q hq M e (fourierTransformShift e a)
  have hm (a : α × β → ↥(retainedModes d L)) (r : α × β) :
      fourierRegisterMode τ J (χ r) (q r) (hq r) (M r) (a r).val = Z a r := by
    have h := fourierRegisterMode_globalShiftIdeal τ J χ q hq M e
      (fun j => (a ((e j).1,(e j).2.1)).val (e j).2.2) r
    simp only [Equiv.apply_symm_apply] at h
    unfold Z
    rw [← show -(fun j => (a ((e j).1,(e j).2.1)).val (e j).2.2) =
        fourierTransformShift e a from funext (fun _ => rfl)]
    exact h
  have hp : jointMatrix P = ∑ a : α × β → ↥(retainedModes d L),
      (∏ r, c r (a r).val) • jointMatrix (Z a) := by
    unfold P fourierRegister
    rw [fourierTensor L c (fun r => fourierRegisterMode τ J (χ r) (q r) (hq r) (M r))]
    simp only [hm]
  have kron {B C : Type} (P : Matrix B B ℂ) (V : Matrix C C ℂ) (u v : B × C) :
      (P ⊗ₖ V) u v = P u.1 v.1 * V u.2 v.2 := rfl
  have hb : globalBlocks (fun _ : Λ₀ => globalShiftJoint T P) =
      ∑ a : α × β → ↥(retainedModes d L), (∏ r, c r (a r).val) •
        globalBlocks (fun _ : Λ₀ => globalShiftJoint T (Z a)) := by
    ext ⟨b,j⟩ ⟨b',j'⟩ : 1
    by_cases he : b = b'
    · simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
        Prod.swap, he, ite_true, globalShiftJoint, kron,
        hp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
    · simp [globalBlocks, Matrix.blockDiagonal_apply, he, Matrix.sum_apply]
  rw [hb, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  exact congrArg (fun z => (∏ r, c r (a r).val) * z)
    (globalShiftIdeal_relabel τ J χ q hq M e (fourierTransformShift e a)
      p T hqmul hχ i t y w x (hx a))

end Q484.Smooth
