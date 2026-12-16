import Q484.Local.TowerNorm
import Q484.Local.GeneratedRadius
import Q484.Readout.SectionEval
import Q484.Readout.DirectionalJet

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Readout
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local

theorem generatedWordBound {K R L J : Type} [Field K] [CommRing R] [Algebra K R]
    [NormedField L] [Algebra K L] [IsUltrametricDist L] [Fintype J]
    (X : J → R) (B : ℝ) (hB : 0 < B)
    (gen : ∀ f : R, ∃ P : MvPolynomial J K, MvPolynomial.aeval X P = f)
    {d : ℕ} (D : Fin d → Derivation K R R) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (ev : R →ₐ[K] L), (∀ a, ‖ev (X a)‖ ≤ B) →
      ∀ k (w : Fin k → Fin d) a, ‖ev (wordDeriv (fun i => D i) w (X a))‖ ≤ B * M ^ k := by
  letI := NormedField.induced K L (algebraMap K L) (algebraMap K L).injective
  choose m hm hd using fun i => generatedDerivativeBound X (fun _ => B) (fun _ => hB)
    gen (D i).toLinearMap.toAddMonoidHom
  let M := 1 + ∑ i, m i
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hm i)
  have hle (i : Fin d) : m i ≤ M :=
    (Finset.single_le_sum (fun j _ => hm j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨M, hM, ?_⟩
  intro ev he
  have eval_bound {f : R} {s : ℝ} (h : ChartBound (K := K) X (fun _ => B) f s) :
      ‖ev f‖ ≤ s := by
    induction h with
    | scalar a => rw [ev.commutes]; exact le_rfl
    | gen i => exact he i
    | add _ _ ih jh =>
      rw [map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ih jh)
    | mul _ _ ih jh =>
      rw [map_mul, norm_mul]
      exact mul_le_mul ih jh (norm_nonneg _) ((norm_nonneg _).trans ih)
    | enlarge _ h ih => exact ih.trans h
  have bound (k : ℕ) (w : Fin k → Fin d) (f : R) (s : ℝ)
      (h : ChartBound (K := K) X (fun _ => B) f s) :
      ChartBound (K := K) X (fun _ => B) (wordDeriv (fun i => D i) w f) (s * M ^ k) := by
    induction k generalizing f s with
    | zero => simpa [wordDeriv] using h
    | succ k ih =>
      rw [wordDeriv, pow_succ', ← mul_assoc]
      apply ih
      refine chartBound_deriv (D (w 0)).toLinearMap.toAddMonoidHom
        (fun a => (D (w 0)).map_algebraMap a) ?_ (zero_le_one.trans hM) ?_ h
      · intro a b
        change D (w 0) (a*b) = D (w 0) a * b + a * D (w 0) b
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
      · exact fun a => (hd (w 0) a).enlarge (mul_le_mul_of_nonneg_left (hle _) hB.le)
  exact fun k w a => eval_bound (bound k w (X a) B (.gen a))

set_option maxHeartbeats 1500000 in
theorem towerDerivative {K L : Type} [Field K] [NormedField L] [Algebra K L]
    [IsUltrametricDist L] {A : Over (Spec (.of K))} {base : fieldSource K ⟶ A}
    {J : Type} [Fintype J] (C : RegularChart A base J) (B : ℝ) (hB : 0 < B)
    {d : ℕ} :
    letI := (sectionConstants C).toAlgebra
    (∀ s : Γ(A.left,C.U), ∃ q : MvPolynomial J K, MvPolynomial.aeval C.coord q = s) →
    ∀ D : Fin d → Derivation K Γ(A.left,C.U) Γ(A.left,C.U),
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L)
      (y : Over.mk (fieldSpecMap K F) ⟶ A) (hy : y.left (⊥ : PrimeSpectrum F) ∈ C.U),
      (∀ a, ‖σ (sectionValue C.U (C.coord a) y.left hy)‖ ≤ B) →
      ∀ k (w : Fin k → Fin d) a,
      ‖σ (sectionValue C.U (wordDeriv (fun i => D i) w (C.coord a)) y.left hy)‖ ≤ B * M ^ k := by
  letI := (sectionConstants C).toAlgebra
  intro gen D
  obtain ⟨M,hM,H⟩ := generatedWordBound (L := L) C.coord B hB gen D
  refine ⟨M,hM,?_⟩
  intro F _ _ σ y hy h
  let ev : Γ(A.left,C.U) →ₐ[K] L :=
    { σ.toRingHom.comp (sectionRing C y hy) with
      commutes' := by
        intro a
        change σ (sectionRing C y hy (sectionConstants C a)) = _
        rw [sectionRing_constants, σ.commutes] }
  exact H ev h

set_option maxHeartbeats 1500000 in
theorem towerDerivativeReceive {K L : Type} [Field K] [NormedField L] [Algebra K L]
    [IsUltrametricDist L] {A : Over (Spec (.of K))} {base : fieldSource K ⟶ A}
    {J : Type} [Fintype J] (C : RegularChart A base J) (B : ℝ) (hB : 0 < B)
    {d : ℕ} :
    letI := (sectionConstants C).toAlgebra
    (∀ s : Γ(A.left,C.U), ∃ q : MvPolynomial J K, MvPolynomial.aeval C.coord q = s) →
    ∀ D : Fin d → Derivation K Γ(A.left,C.U) Γ(A.left,C.U),
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {F : Type} [Field F] [Algebra K F] (σ : F →ₐ[K] L)
      {T : Type} [NormedField T] [Algebra F T] (_ : ∀ x, ‖σ x‖ = ‖algebraMap F T x‖)
      (y : Over.mk (fieldSpecMap K F) ⟶ A) (hy : y.left (⊥ : PrimeSpectrum F) ∈ C.U),
      (∀ a, ‖algebraMap F T (sectionValue C.U (C.coord a) y.left hy)‖ ≤ B) →
      ∀ k (w : Fin k → Fin d) a,
      ‖algebraMap F T (sectionValue C.U (wordDeriv (fun i => D i) w (C.coord a)) y.left hy)‖ ≤ B * M ^ k := by
  letI := (sectionConstants C).toAlgebra
  intro gen D
  obtain ⟨M,hM,H⟩ := towerDerivative (L := L) C B hB gen D
  refine ⟨M,hM,?_⟩
  intro F _ _ σ T _ _ hnorm y hy h k w a
  rw [← hnorm]
  exact H σ y hy (fun b => (hnorm _).le.trans (h b)) k w a

end Q484.Local
