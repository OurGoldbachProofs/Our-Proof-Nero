import Q484.PositiveSection.ZeroJetFlow
import Q484.PositiveSection.ZeroJetBaseChange

namespace Q484.PositiveSection
open Q484.Readout Q484.Smooth Q484.Local NumberField MvPolynomial

theorem zeroJetBaseChangeArch {K I : Type} [Field K] [NumberField K] [Fintype I] {l : ℕ}
    (W : Fin l → I → MvPolynomial I K) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (ψ : F →+* ℂ) i j c,
      ‖ψ ((MvPolynomial.map (algebraMap K F) (W i j)).coeff c)‖ ≤ Real.exp G := by
  classical
  obtain ⟨B,hB,harch⟩ := flowUniform W
  refine ⟨Real.log B, Real.log_nonneg hB, ?_⟩
  intro F _ _ _ ψ i j c
  have h := simplexMass_partial (MvPolynomial.map (ψ.comp (algebraMap K F)) (W i j)) {c}
  rw [Finset.sum_singleton, coeff_map] at h
  rw [coeff_map, Real.exp_log (zero_lt_one.trans_le hB)]
  exact h.trans (harch _ i j)

variable {F I U : Type*} [Field F] [NumberField F] {l : ℕ}

private theorem zeroJetFiniteFamily {A : Type*} [Finite A] (p : A → MvPolynomial I F) :
    ∃ f : FinitePlace F → ℝ, (∀ v, 0 ≤ f v) ∧
      ∀ (v : FinitePlace F) i m, v ((p i).coeff m) ≤ Real.exp (f v) := by
  classical
  have aux (v : FinitePlace F) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i m, v ((p i).coeff m) ≤ Real.exp B := by
    let Z := fun t : Σ i : A, ↥(p i).support => v ((p t.1).coeff t.2.val)
    obtain ⟨C,hC⟩ := (Set.finite_range Z).bddAbove
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro i m
    by_cases hm : m ∈ (p i).support
    · have hc : v ((p i).coeff m) ≤ C := hC ⟨⟨i,⟨m,hm⟩⟩,rfl⟩
      exact (hc.trans (le_max_right _ _)).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    · rw [notMem_support_iff.mp hm, map_zero]
      exact (Real.exp_pos _).le
  choose f hf h using aux
  exact ⟨f,hf,h⟩

set_option maxHeartbeats 1800000 in
theorem zeroJetDerivativeArch [Fintype I] (W : Fin l → I → MvPolynomial I F)
    (q : U → MvPolynomial I F) (K d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hP : ∀ (ψ : F →+* ℂ) u c, ‖ψ ((q u).coeff c)‖ ≤ Real.exp H)
    (hW : ∀ (ψ : F →+* ℂ) i j c, ‖ψ ((W i j).coeff c)‖ ≤ Real.exp G) (hG : 0 ≤ G) :
    let P := fun (n : ℕ) (w : Fin n → Fin l) (u : U) =>
      wordDeriv (fun i p => ∑ j, W i j * pderiv j p) w (q u)
    (∀ n ≤ K, ∀ w u, (P n w u).totalDegree ≤ d + K*e) ∧
    ∀ (ψ : F →+* ℂ) n, n ≤ K → ∀ w u c, ‖ψ ((P n w u).coeff c)‖ ≤
      Real.exp (H + Real.log (((d:ℝ)+1)^Fintype.card I) +
        K * (G + Real.log ((((Fintype.card I:ℝ)+1)*((e:ℝ)+1)^Fintype.card I) *
          (((d+K*e:ℕ):ℝ)+1)))) := by
  classical
  intro P
  obtain ⟨g,hg,hw⟩ := zeroJetFiniteFamily (fun ij : Fin l × I => W ij.1 ij.2)
  choose f hf hp using (fun u => zeroJetFiniteFamily (fun _ : Unit => q u))
  have result (u : U) :=
    zeroJetFlow W (fun _ : Unit => q u) K d e (fun _ => hd u) he
      (f u) g (fun _ => H) (fun _ => G) hg (fun _ => hG) (hp u)
      (fun v i j => hw v (i,j)) (fun v _ => hP v.embedding u) (fun v => hW v.embedding)
  constructor
  · intro n hn w u
    exact (result u).1 n hn w ()
  · intro ψ n hn w u c
    have h := (result u).2.2 (InfinitePlace.mk ψ) n hn w () c
    rw [InfinitePlace.norm_embedding_eq] at h
    exact h

end Q484.PositiveSection
