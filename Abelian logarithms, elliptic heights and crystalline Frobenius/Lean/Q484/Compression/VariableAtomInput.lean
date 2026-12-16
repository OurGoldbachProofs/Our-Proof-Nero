import Q484.Compression.GridAtom
import Q484.Compression.ReadoutCharacter

namespace Q484.Compression
open Q484.Smooth Q484.Readout

variable {σ Λ D W κ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [DecidableEq Λ] {n N : ℕ} [NeZero N]
    (H : AddSubgroup (Fin n → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

theorem variable_atom_input (full : Finset σ)
    (v : ↥full → Λ → Fin n → ZMod N) (B : ↥full → Fin n → ℂ)
    (e : Λ ≃ D × H) (rep : ↥full → D → Fin n → ZMod N)
    (he : ∀ j t, v j t = rep j (e t).1 + (e t).2.val)
    (δ : W → κ → ↥full → Fin n → ℤ)
    (proper : W → κ → σ → ℂ) (c : W → κ → (↥full → D) → ℂ) :
    let z := gridLabelB full B
    let V := fun w a (t : ↥full → Λ) => atomPhase full (gridLabelA full v) z (δ w a) (proper w a) (c w a (fun j => (e (t j)).1)) t
    let u := V
    let b := fun w a => atomLinear full z (δ w a) (proper w a)
    let d := fun w a (p : ↥full → D) => Complex.exp (c w a p) *
      ∏ j, gridCharacter (fun i => (δ w a j i : ZMod N)) (rep j (p j))
    (∀ w a t, (u w a t).2 = b w a) ∧
    (∀ w a t, Complex.exp (u w a t).1 =
      d w a (fun j => (e (t j)).1) * ∏ j, gridLabel H (δ w a j) (e (t j)).2) ∧
    (∀ w a (j : ↥full), b w a j.val = z j (δ w a j)) := by
  intro z V u b d

  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro w a t
    change Complex.exp (c w a (fun j => (e (t j)).1) + ∑ j, gridLabelA full v j (t j) (δ w a j)) = _
    unfold d
    rw [Complex.exp_add, Complex.exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (Complex.exp (c w a (fun j => (e (t j)).1)) * ·) (Finset.prod_congr rfl fun j _ => ?_)
    rw [gridLabelA, readout_character, he, AddChar.map_add_eq_mul]
    rfl
  · intro w a j
    simp [b, atomLinear, j.property]

end Q484.Compression





