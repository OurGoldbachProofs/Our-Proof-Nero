import Q484.JointCrystal.ReductionKummer
import Q484.JointCrystal.Coordinates
import Q484.JointCrystal.Comparison

namespace Q484.JointCrystal
open Q484.Crystal
noncomputable section
variable {ι κ : Type} [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] {k : ℕ}

def markMatrix (i j : κ → ι) (e : ℂ) (u : ι → ℂ × ℂ) (c : κ → ℂ) :=
  jetMatrix (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (Sum.elim (fun z : ι × Fin 2 => if z.2 = 0 then -(u z.1).1 else -(u z.1).2) c)
    (markCross i j e u)

def resetLog (x y : Col ι κ → ℂ) (a : ι) : ℂ × ℂ :=
  ((x (.log a 0) - y (.log a 0)) / x .scalar,
   (x (.log a 1) - y (.log a 1)) / x .scalar)

def resetCenter (i j : κ → ι) (e : ℂ) (x y : Col ι κ → ℂ) (a : κ) : ℂ :=
  (y (.center a) - x (.center a) - markCross i j e (resetLog x y) (logPart x) a)
    / x .scalar

def resetOp (k : ℕ) (i j : κ → ι) (e : ℂ) (x y : Col ι κ → ℂ) :=
  tensorCLM k (markMatrix i j e (resetLog x y) (resetCenter i j e x y))

theorem resetOp_power (i j : κ → ι) (e : ℂ) (x y : Col ι κ → ℂ)
    (hx : x .scalar ≠ 0) (hy : ∀ a, pureColumn a → x a = y a) :
    resetOp k i j e x y (tensorPower k x) = tensorPower k y := by
  rw [resetOp,tensorCLM_apply,tensorOp_power]
  apply congrArg
  rw [markMatrix,jetMatrix, LinearMap.toMatrix'_mulVec]
  funext a
  cases a with
  | log l r =>
    fin_cases r <;> simp [jetMap,resetLog] <;> field_simp <;> ring
  | center l =>
    change x (.center l) + markCross i j e (resetLog x y) (logPart x) l +
      x .scalar * resetCenter i j e x y l = y (.center l)
    unfold resetCenter
    field_simp
    ring
  | moving a b => simpa [jetMap] using hy (.moving a b) trivial
  | scalar => exact hy .scalar trivial
  | fixed a b => exact hy (.fixed a b) trivial

def marksStable (i j : κ → ι) (e : ℂ) (W : Submodule ℂ (FrameTensor ι κ k)) : Prop :=
  ∀ u c, ∀ v ∈ W, tensorOp k (markMatrix i j e u c) v ∈ W

theorem reset_stable (i j : κ → ι) (e : ℂ) (W : Submodule ℂ (FrameTensor ι κ k))
    (hs : marksStable i j e W) (x y : Col ι κ → ℂ) :
    ∀ v ∈ W, resetOp k i j e x y v ∈ W := hs _ _

theorem restore_grid {N : ℕ} (i j : κ → ι) (e : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hu : U.det ≠ 0) (a : Node ι κ N) :
    let x := rawFrame (ι := ι) (κ := κ) U (fiveShears (shearAt a)) 0
    let y := rawFrame U (fiveShears (shearAt a)) (markAt a)
    resetOp k i j e x y (tensorPower k x) = gridVector k U a := by
  intro x y
  apply resetOp_power i j e x y hu
  intro t ht
  cases t <;> simp [pureColumn] at ht <;> rfl

end
end Q484.JointCrystal
