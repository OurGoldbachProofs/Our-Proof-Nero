import Q484.Tensor.SliceMatrix
import Q484.Smooth.GridFromTerms
import Q484.Criterion.StreamReal

namespace Q484.Tensor
open Q484.Smooth Q484.Criterion
noncomputable section
variable {H m N s : ℕ}

def sliceBits (m s : ℕ) : (Fin (m*s) → Fin 2) ≃ sliceWords m s where
  toFun w j := decide (w j = 1)
  invFun w j := if w j then 1 else 0
  left_inv w := by
    funext j
    change (if decide (w j = 1) then (1 : Fin 2) else 0) = w j
    generalize w j = b
    fin_cases b <;> decide
  right_inv w := by
    funext j
    change decide ((if w j then (1 : Fin 2) else 0) = 1) = w j
    cases w j <;> decide

theorem sliceBits_apply (w : Fin (m*s) → Fin 2) (j : Fin (m*s)) :
    sliceBits m s w j = decide (w j = 1) := rfl

def sliceCoords (H m N s : ℕ) :
    ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))) ≃
      (sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s) where
  toFun p := (sliceBits m s (p.1 0),
    ((Fintype.equivFin _).symm (p.2 0), sliceBits m s (p.1 1)),
    ((Fintype.equivFin _).symm (p.2 1), sliceBits m s (p.1 2)))
  invFun p := (![ (sliceBits m s).symm p.1, (sliceBits m s).symm p.2.1.2,
    (sliceBits m s).symm p.2.2.2 ], ![Fintype.equivFin _ p.2.1.1, Fintype.equivFin _ p.2.2.1])
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      fin_cases i <;> simp
    · funext i
      fin_cases i <;> simp
  right_inv := by
    intro p
    simp

theorem sliceIdentity (u : Fin 3 → Fin (m*s) → Fin 2)
    (v : Fin 2 → Fin (Fintype.card (sliceData H m N s))) :
    exactTest N s m H (sliceCoords H m N s (u,v)) = stationIdentity u v := by
  classical
  simp only [sliceCoords, Equiv.coe_fn_mk, exactTest, stationIdentity, Prod.mk.injEq,
    Equiv.apply_eq_iff_eq, Fin.forall_fin_succ, Fin.succ_zero_eq_one]
  simp
  split_ifs <;> grind

variable {I F : Type} [Fintype I] [DecidableEq I] [Field F]

def sliceStation (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F) :
    Matrix (Fin 3 → Fin (m*s) → Fin 2) (Fin 2 → Fin (Fintype.card (sliceData H m N s))) F :=
  Matrix.of fun u v =>
    let p := sliceCoords H m N s (u,v)
    sliceMatrix ops word out input (p.1,p.2.1) p.2.2

theorem sliceStation_eq (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F) (u v) :
    sliceStation ops out input u v =
      sliceK ops word out input (sliceCoords H m N s (u,v)) := by
  simp only [sliceStation, Matrix.of_apply, sliceMatrix, sliceK, Matrix.mul_assoc]

theorem sliceStation_bounds (ops : Fin (m*s) × Bool → Matrix I I F)
    (out : Matrix (sliceEndpoint H m N s) I F)
    (input : Matrix I (sliceEndpoint H m N s) F)
    (σ₀ : F →+* ℂ) {B ε : ℝ}
    (hb : ∀ (σ : F →+* ℂ) i j, ‖σ (sliceMatrix ops word out input i j)‖ ≤ B)
    (he : Real.sqrt (∑ a, ‖σ₀ (sliceK ops word out input a) - exactTest N s m H a‖^2) ≤ ε) :
    (∀ (σ : F →+* ℂ) u v, ‖σ (sliceStation ops out input u v)‖ ≤ B) ∧
    (∀ u v, ‖stationIdentity u v - σ₀ (sliceStation ops out input u v)‖ ≤ ε) := by
  constructor
  · intro σ u v
    exact hb σ _ _
  intro u v
  rw [sliceStation_eq, ← sliceIdentity (H := H) (m := m) (N := N) (s := s), norm_sub_rev]
  let p := sliceCoords H m N s (u,v)
  let f := fun a => ‖σ₀ (sliceK ops word out input a) - exactTest N s m H a‖
  have h : f p ^ 2 ≤ ∑ a, f a ^ 2 :=
    Finset.single_le_sum (f := fun a => f a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (show 0 ≤ f p from norm_nonneg _)] at h'
  exact h'.trans he

end
end Q484.Tensor
