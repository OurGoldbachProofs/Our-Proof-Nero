import Mathlib

namespace Q484.Crystal

theorem trace_transport_completion_scalar {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (a : ∀ n : ℕ, R ⧸ I^(n+1))
    (h : ∀ n m : ℕ, ∀ hnm : n ≤ m, Ideal.Quotient.factor
      (show I^(m+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))
      (a m) = a n) :
    ∃ x : R, ∀ n : ℕ, Ideal.Quotient.mk (I^(n+1)) x = a n := by
  choose f hf using fun n => Ideal.Quotient.mk_surjective (a n)
  have read (n m : ℕ) (hnm : n ≤ m) : Ideal.Quotient.mk (I^(n+1)) (f m) = a n := by
    have e := h n m hnm
    rw [← hf m, Ideal.Quotient.factor_mk] at e
    exact e
  obtain ⟨x, hx⟩ := IsPrecomplete.prec' (I := I) f (by
    intro n m hnm
    have d : f n - f m ∈ I^(n+1) :=
      Ideal.Quotient.eq.mp ((hf n).trans (read n m hnm).symm)
    have d' : f n - f m ∈ I^n := Ideal.pow_le_pow_right n.le_succ d
    simpa [SModEq.sub_mem] using d')
  refine ⟨x, fun n => ?_⟩
  have d : f (n+1) - x ∈ I^(n+1) := by simpa [SModEq.sub_mem] using hx (n+1)
  exact (Ideal.Quotient.eq.mpr d).symm.trans (read n (n+1) n.le_succ)

theorem trace_transport_matrix_completion_ideal {R : Type*} [CommRing R]
    (I : Ideal R) [IsAdicComplete I R] {ι κ : Type*}
    (A : ∀ n : ℕ, Matrix ι κ (R ⧸ I^(n+1)))
    (h : ∀ n m : ℕ, ∀ hnm : n ≤ m, (A m).map (Ideal.Quotient.factor
      (show I^(m+1) ≤ I^(n+1) from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))) = A n) :
    ∃! M : Matrix ι κ R, ∀ n : ℕ, M.map (Ideal.Quotient.mk (I^(n+1))) = A n := by
  choose f hf using fun (i : ι) (j : κ) =>
    trace_transport_completion_scalar I (fun n => A n i j)
      (fun n m hnm => congrFun (congrFun (h n m hnm) i) j)
  refine ⟨Matrix.of f, fun n => ?_, fun M hM => ?_⟩
  · ext i j
    exact hf i j n
  · funext i
    apply IsHausdorff.funext' I
    intro n j
    cases n with
    | zero => exact Ideal.Quotient.eq.mpr (by simp)
    | succ n =>
      exact (congrFun (congrFun (hM n) i) j).trans (hf i j n).symm

theorem trace_transport_matrix_completion (R : Type*) [CommRing R] (p : ℕ)
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    (A : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (R ⧸ (Ideal.span {(p:R)})^(n+1)))
    (h : ∀ n m : ℕ, ∀ hnm : n ≤ m, (A m).map (Ideal.Quotient.factor
      (show (Ideal.span {(p:R)})^(m+1) ≤ (Ideal.span {(p:R)})^(n+1)
        from Ideal.pow_le_pow_right (Nat.succ_le_succ hnm))) = A n) :
    ∃! M : Matrix (Fin 2) (Fin 2) R, ∀ n : ℕ,
      M.map (Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))) = A n :=
  trace_transport_matrix_completion_ideal (Ideal.span {(p:R)}) A h

end Q484.Crystal

