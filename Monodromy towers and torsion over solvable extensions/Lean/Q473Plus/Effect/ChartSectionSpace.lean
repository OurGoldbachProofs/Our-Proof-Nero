import Q473Plus.Effect.BigThreshold
namespace Q473Plus.Effect
open scoped Pointwise
variable {k S J : Type} [Field k] [Field S] [Algebra k S]

def chartFactor (h t : J → Sˣ) (d : ℤ × ℤ) (i : J) : S :=
  ((h i ^ d.1 * t i ^ d.2 : Sˣ) : S)

theorem factor_add (h t : J → Sˣ) (d e : ℤ × ℤ) (i : J) :
    chartFactor h t (d+e) i = chartFactor h t d i * chartFactor h t e i := by
  unfold chartFactor
  simp only [Prod.fst_add,Prod.snd_add,zpow_add,Units.val_mul]
  ring

def chartSpace (A : J → Subalgebra k S) (h t : J → Sˣ)
    (d : ℤ × ℤ) : Submodule k S where
  carrier := {s | ∀ i, s * chartFactor h t d i ∈ A i}
  zero_mem' := fun i => by simp
  add_mem' := fun {x y} hx hy i => by rw [add_mul]; exact (A i).add_mem (hx i) (hy i)
  smul_mem' := fun a x hx i => by rw [smul_mul_assoc]; exact (A i).smul_mem (hx i) a

theorem chart_one (A : J → Subalgebra k S) (h t : J → Sˣ) :
    (1 : S) ∈ chartSpace A h t (0,0) := by
  intro i
  simp [chartFactor]

theorem chart_mul (A : J → Subalgebra k S) (h t : J → Sˣ) (d e : ℤ × ℤ) :
    chartSpace A h t d * chartSpace A h t e ≤ chartSpace A h t (d+e) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy i
  rw [factor_add,mul_mul_mul_comm]
  exact (A i).mul_mem (hx i) (hy i)

theorem chart_extend {l : ℕ} (A : J → Subalgebra k S) (h t : J → Sˣ)
    (H : Fin l → S) (pivot : ∀ i, ∃ j, H j = (↑(h i) : S)⁻¹)
    (a : ℕ) (s : S) (reg : ∀ i j, s * H j * (t i : S)^a ∈ A i) :
    s ∈ chartSpace A h t (-1,a) := by
  intro i
  obtain ⟨j,hj⟩ := pivot i
  simpa [chartFactor,hj,mul_assoc] using reg i j
end Q473Plus.Effect
