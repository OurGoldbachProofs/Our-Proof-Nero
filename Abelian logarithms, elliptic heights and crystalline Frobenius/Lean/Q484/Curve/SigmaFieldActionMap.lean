import Mathlib

namespace Q484.Curve

variable {F K X : Type*} [Field F] [Field K] {n a : ℕ}

theorem sigmaMatrixSpanMap (e : F →+* K) (r : X → Matrix (Fin n) (Fin a) F)
    (h : Submodule.span F (Set.range r) = ⊤) :
    Submodule.span K (Set.range fun x => (r x).map e) = ⊤ := by
  let U := Submodule.span K (Set.range fun x => (r x).map e)
  have mem (M : Matrix (Fin n) (Fin a) F) : M.map e ∈ U := by
    have hm : M ∈ Submodule.span F (Set.range r) := by rw [h]; trivial
    induction hm using Submodule.span_induction with
    | mem M hM =>
      obtain ⟨x,rfl⟩ := hM
      exact Submodule.subset_span ⟨x,rfl⟩
    | zero =>
      rw [show (0 : Matrix (Fin n) (Fin a) F).map e = 0 by ext; simp]
      exact U.zero_mem
    | add M N _ _ hM hN =>
      rw [show (M + N).map e = M.map e + N.map e by ext; simp]
      exact U.add_mem hM hN
    | smul c M _ hM =>
      rw [show (c • M).map e = e c • M.map e by ext; simp]
      exact U.smul_mem _ hM
  apply top_unique
  intro M _
  change M ∈ U
  rw [Matrix.matrix_eq_sum_single M]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  have he : (Matrix.single i j (1 : F)).map e = Matrix.single i j (1 : K) := by
    ext k l
    simp [Matrix.single_apply,apply_ite e]
  have hu := U.smul_mem (M i j) (mem (Matrix.single i j 1))
  rw [he,Matrix.smul_single,smul_eq_mul,mul_one] at hu
  exact hu

theorem sigmaFieldActionMap_span {D E : Type*} [Ring D] [Algebra ℚ D] [Ring E] [Algebra ℚ E]
    [CharZero F] [CharZero K] (e : F →ₐ[ℚ] K) (inc : D →ₐ[ℚ] E)
    (r : E →ₐ[ℚ] Matrix (Fin n) (Fin n) F)
    (h : Submodule.span F (Set.range (r.comp inc)) = ⊤) :
    Submodule.span K (Set.range ((e.mapMatrix.comp r).comp inc)) = ⊤ :=
  sigmaMatrixSpanMap e.toRingHom (r.comp inc) h

end Q484.Curve
