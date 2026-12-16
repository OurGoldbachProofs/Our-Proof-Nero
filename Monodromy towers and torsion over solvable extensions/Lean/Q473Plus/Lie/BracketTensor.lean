import Q473Plus.Lie.TensorSolve
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas

variable {r : ℕ} {σ R : Type}

def pos3 (t : Fin 3) (i : Fin r) : Fin (3*r) := finProdFinEquiv (t,i)
def block3 (i : Fin (3*r)) : Fin 3 := (finProdFinEquiv.symm i : Fin 3 × Fin r).1
def local3 (i : Fin (3*r)) : Fin r := (finProdFinEquiv.symm i : Fin 3 × Fin r).2

@[simp] theorem block_pos (t : Fin 3) (i : Fin r) : block3 (pos3 t i) = t := by
  simp [block3,pos3]

@[simp] theorem local_pos (t : Fin 3) (i : Fin r) : local3 (pos3 t i) = i := by
  simp [local3,pos3]

def mate (t : Fin 3) : Fin 3 := if t = 0 then 1 else if t = 1 then 0 else 2
def weight (t : Fin 3) : ℤ := if t = 2 then 1 else 2

def bracketTensor (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) : Tensors (Formula ℤ σ) (3*r) r where
  B k i j := if block3 i = block3 k + 1 then
    if block3 j = block3 k + 2 then b (local3 k) (local3 i) (local3 j) else .coeff 0
    else .coeff 0
  L k i := if block3 i = mate (block3 k) then
    if local3 i = local3 k then .coeff (weight (block3 k)) else .coeff 0 else .coeff 0
  E k i j := if block3 i = block3 j then b k (local3 i) (local3 j) else .coeff 0
  φ t i := if block3 i = t then f (local3 i) else .coeff 0

theorem sum_blocks [AddCommMonoid R] (g : Fin (3*r) → R) :
    ∑ i, g i = ∑ t : Fin 3, ∑ i : Fin r, g (pos3 t i) := by
  rw [← Fintype.sum_prod_type' (fun t i => g (pos3 t i))]
  exact (Equiv.sum_comp (finProdFinEquiv : Fin 3 × Fin r ≃ Fin (3*r)) g).symm

variable [CommRing R] (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (ev : MvPolynomial σ ℤ →+* R)
    (x y : Fin (3*r) → R)

theorem bracket_row (t : Fin 3) (k : Fin r) :
    (∑ i, ∑ j, ev (poly id ((bracketTensor b f).B (pos3 t k) i j)) * x i * y j) =
    ∑ i, ∑ j, ev (poly id (b k i j)) * x (pos3 (t+1) i) * y (pos3 (t+2) j) := by
  rw [sum_blocks]
  rw [Finset.sum_eq_single (t+1)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [sum_blocks,Finset.sum_eq_single (t+2)]
    · simp [bracketTensor]
    · intro u _ hu
      simp [bracketTensor,hu,poly]
    · simp
  · intro u _ hu
    simp [bracketTensor,hu,poly]
  · simp

theorem detection_row (t : Fin 3) :
    (∑ i, ev (poly id ((bracketTensor b f).φ t i)) * x i) =
    ∑ i, ev (poly id (f i)) * x (pos3 t i) := by
  rw [sum_blocks,Finset.sum_eq_single t]
  · simp [bracketTensor]
  · intro u _ hu
    simp [bracketTensor,hu,poly]
  · simp

end Q473Plus.Lie.Grid
