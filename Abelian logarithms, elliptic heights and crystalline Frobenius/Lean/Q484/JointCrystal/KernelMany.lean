import Q484.Crystal.Anchor

namespace Q484.JointCrystal
open MvPolynomial Q484.Crystal
noncomputable section

variable {ι σ K : Type*} [Field K] [CharZero K]

def freeEntries (m : ι → K) (B : σ → Matrix (Fin 2) (Fin 2) K) :
    ι ⊕ (σ × Fin 3) → K :=
  Sum.elim m (fun t => ![B t.1 0 0, B t.1 0 1, B t.1 1 0] t.2)

private def vars (ι σ : Type*) : ι ⊕ (σ × Fin 3) → MvPolynomial (ι ⊕ (σ × Fin 5)) ℚ :=
  let U := fun s : σ => fun i : Fin 5 =>
    !![(1 : MvPolynomial (ι ⊕ (σ × Fin 5)) ℚ), X (.inr (s,i)); 0, 1]
  let L := fun s : σ => fun i : Fin 5 =>
    !![(1 : MvPolynomial (ι ⊕ (σ × Fin 5)) ℚ), 0; X (.inr (s,i)), 1]
  let B := fun s => U s 0 * L s 1 * U s 2 * L s 3 * U s 4
  Sum.elim (fun i => X (.inl i)) (fun t => ![B t.1 0 0, B t.1 0 1, B t.1 1 0] t.2)

private theorem eval_vars (x : ι ⊕ (σ × Fin 5) → K)
    (p : MvPolynomial (ι ⊕ (σ × Fin 3)) ℚ) :
    aeval x (aeval (vars ι σ) p) = aeval (freeEntries (fun i => x (.inl i))
      (fun s => fiveShears (fun j => x (.inr (s,j))))) p := by
  have h : (aeval x : MvPolynomial (ι ⊕ (σ × Fin 5)) ℚ →ₐ[ℚ] K).comp
      (aeval (vars ι σ)) = aeval (freeEntries (fun i => x (.inl i))
      (fun s => fiveShears (fun j => x (.inr (s,j))))) := by
    ext i
    rcases i with i | ⟨s,j⟩
    · simp [vars,freeEntries]
    · fin_cases j <;> simp [vars,freeEntries,fiveShears,upperShear,lowerShear,
        Matrix.mul_apply, Fin.sum_univ_two]
  exact DFunLike.congr_fun h p

def manyEntries (m : ι → K) (B : σ → Matrix (Fin 2) (Fin 2) K) :
    ι ⊕ (σ × (Fin 2 × Fin 2)) → K :=
  Sum.elim m (fun t => B t.1 t.2.1 t.2.2)

private def selectThree (ι σ : Type*) :
    ι ⊕ (σ × Fin 3) → ι ⊕ (σ × (Fin 2 × Fin 2)) :=
  Sum.elim Sum.inl (fun t => .inr (t.1,![(0,0),(0,1),(1,0)] t.2))

private theorem select_eval (m : ι → K) (B : σ → Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (ι ⊕ (σ × Fin 3)) ℚ) :
    aeval (manyEntries m B) (rename (selectThree ι σ) p) = aeval (freeEntries m B) p := by
  have h : manyEntries m B ∘ selectThree ι σ = freeEntries m B := by
    funext i
    rcases i with i | ⟨s,j⟩
    · rfl
    · fin_cases j <;> rfl
  rw [aeval_rename,h]

theorem many_independent (F : Type*) [Field F] [CharZero F] [Algebra F K]
    [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (m : ι → K) (B : σ → Matrix (Fin 2) (Fin 2) K)
    (test : ∀ p : MvPolynomial (ι ⊕ (σ × (Fin 2 × Fin 2))) ℚ,
      ∀ (n : ι → ℤ) (z : σ → Fin 5 → ℤ),
      aeval (manyEntries (fun i => (n i : ℂ))
        (fun s => fiveShears (fun j => (z s j : ℂ)))) p ≠ 0 →
      aeval (manyEntries m B) p ≠ 0) :
    AlgebraicIndependent F (freeEntries m B) := by
  classical
  suffices h : AlgebraicIndependent ℚ (freeEntries m B) from h.extendScalars F
  apply algebraicIndependent_iff.mpr
  intro p hp
  have hz : aeval (vars ι σ) p = 0 := by
    by_contra h
    obtain ⟨a,ha⟩ := Q484.Main.integralAnchor (K := ℂ) _ h
    rw [eval_vars] at ha
    refine test (rename (selectThree ι σ) p) (fun i => a (.inl i))
      (fun s j => a (.inr (s,j))) ?_ ((select_eval m B p).trans hp)
    rw [select_eval]
    exact ha
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  let S : ι ⊕ (σ × Fin 3) → Set K := fun _ => {a | a ≠ 0}
  apply MvPolynomial.funext_set S (fun _ => (Set.finite_singleton (0 : K)).infinite_compl)
  intro x hx
  let A := fun s : σ => !![x (.inr (s,0)), x (.inr (s,1)); x (.inr (s,2)),
    (1 + x (.inr (s,1)) * x (.inr (s,2))) / x (.inr (s,0))]
  have hd (s : σ) : (A s).det = 1 := by
    have ha : x (.inr (s,0)) ≠ 0 := hx _ (Set.mem_univ _)
    simp [A, Matrix.det_fin_two, mul_div_cancel₀ _ ha]
  choose z h using fun s => fiveShears_surj (A s) (hd s)
  let y : ι ⊕ (σ × Fin 5) → K := Sum.elim (fun i => x (.inl i)) (fun t => z t.1 t.2)
  have he : freeEntries (fun i => y (.inl i))
      (fun s => fiveShears (fun j => y (.inr (s,j)))) = x := by
    change freeEntries (fun i => x (.inl i)) (fun s => fiveShears (z s)) = x
    rw [funext h]
    funext i
    rcases i with i | ⟨s,j⟩
    · rfl
    · fin_cases j <;> rfl
  rw [map_zero,eval_map]
  change aeval x p = 0
  exact (congrArg (fun w => aeval w p) he.symm).trans
    ((eval_vars y p).symm.trans (by rw [hz,map_zero]))

end
end Q484.JointCrystal

