import Q484.Tensor.ChainDen
import Q484.Tensor.WordEval
import Q484.Criterion.ScaledSampleCost

namespace Q484.Tensor
open NumberField Q484.Smooth Q484.Readout Module MvPolynomial

variable {F I J : Type} [Field F] [NumberField F] [Fintype I] [Fintype J]

/-- The single-sample input of integralScaledPowerSample. -/
theorem actualSingleCost (G : Ideal (𝓞 F)) (hG : G ≠ ⊥)
    (M : Matrix I J F) (hden : ∀ i j, IdealClears G (M i j))
    (q t : ℕ) (cost : ℝ)
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm G : ℝ) / (finrank ℚ F : ℝ)) ≤ cost)
    (h : ∃ j : I × J, M j.1 j.2 ≠ 0) :
    Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (FractionalIdeal.absNorm
        (shiftFraction 0 (fun j : I × J => M j.1 j.2) h) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost := by
  let T := fun j : I × J => M j.1 j.2
  have hle : (G : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≤ shiftFraction 0 T h := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (FractionalIdeal.mem_coeIdeal (nonZeroDivisors (𝓞 F))).mp hz
    change algebraMap (𝓞 F) F y ∈ shiftIdeal 0 T
    rw [mem_shiftIdeal]
    intro b
    simpa only [pow_zero, one_mul, T] using hden b.1 b.2 y hy
  have hall := fractional_absNorm_antitone (FractionalIdeal.coeIdeal_ne_zero.mpr hG) hle
  rw [FractionalIdeal.coeIdeal_absNorm] at hall
  have habs : (FractionalIdeal.absNorm (shiftFraction 0 T h) : ℝ) ≤
      (Ideal.absNorm G : ℝ) := by exact_mod_cast hall
  have hpos : 0 < (FractionalIdeal.absNorm (shiftFraction 0 T h) : ℝ) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne
      (Ne.symm (mt FractionalIdeal.absNorm_eq_zero_iff.mp (shiftFraction_ne 0 T h)))
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right
      (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos habs)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) budget

/-- One common letter ideal controls the full family. N can index all
place/grid pairs and L may vary with the index. -/
theorem actualGridCost {N V W Z U : Type} [DecidableEq I]
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (x : N → V → F)
    (zs : List Z) (s : Z → Finset W) (w : Z → W → F) (c : Z → Matrix I I F)
    (letters : Z → W → List U) (last : Z → W → U)
    (L : N → U → Matrix I I (MvPolynomial V F))
    (se : Finset W) (we : W → F) (ce : Matrix I J F) (letr : W → List U)
    (E : W → Matrix I J F) (n : ℕ)
    (hl : ∀ z k, k ∈ s z → (letters z k).length ≤ n)
    (hle : ∀ k ∈ se, (letr k).length ≤ n)
    (hw : ∀ z k, k ∈ s z → IdealClears G (w z k))
    (hc : ∀ z i j, IdealClears G (c z i j))
    (hop : ∀ a u i j, IdealClears G (eval (x a) (L a u i j)))
    (hwe : ∀ k ∈ se, IdealClears G (we k))
    (hce : ∀ i j, IdealClears G (ce i j))
    (he : ∀ k ∈ se, ∀ i j, IdealClears G (E k i j))
    (q t : ℕ) (cost : ℝ)
    (budget : Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (Ideal.absNorm (G ^ ((n+2)*(zs.length+1))) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost) (a : N) :
    let words := zs.map fun z => weightedWords (s z) (fun k => C (w z k))
      ((c z).map C) (letters z) (L a) (fun k => L a (last z k))
    let term := weightedWords se (fun k => C (we k)) (ce.map C) letr (L a)
      (fun k => (E k).map C)
    let M := (words.prod * term).map (eval (x a))
    ∀ h : ∃ j : I × J, M j.1 j.2 ≠ 0,
    Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) +
      q + t * (Real.logb 2 (FractionalIdeal.absNorm
        (shiftFraction 0 (fun j : I × J => M j.1 j.2) h) : ℝ) /
        (finrank ℚ F : ℝ)) ≤ cost := by
  intro words term M
  refine actualSingleCost (G ^ ((n+2)*(zs.length+1))) (pow_ne_zero _ hG) M ?_ q t cost budget
  intro i j
  dsimp only [M, words, term]
  rw [weightedWords_chain_eval, weightedWords_eval]
  have hE : (fun k => ((E k).map (C : F →+* MvPolynomial V F)).map (eval (x a))) = E := by
    funext k
    ext b d
    simp
  rw [hE]
  simpa only [Finset.prod_singleton] using
    chain_word_clear (fun _ : Unit => G) {()} zs s w c letters last
      (fun u => (L a u).map (eval (x a))) se we ce letr E n hl hle
      (fun z k hk => ⟨(), by simp, hw z k hk⟩)
      (fun z b d => ⟨(), by simp, hc z b d⟩)
      (fun u b d => ⟨(), by simp, hop a u b d⟩)
      (fun k hk => ⟨(), by simp, hwe k hk⟩)
      (fun b d => ⟨(), by simp, hce b d⟩)
      (fun k hk b d => ⟨(), by simp, he k hk b d⟩) i j

end Q484.Tensor
