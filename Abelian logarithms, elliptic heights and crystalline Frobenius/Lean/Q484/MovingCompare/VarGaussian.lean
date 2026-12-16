import Q484.Upper.Gaussian

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Q484.Criterion
open scoped Matrix.Norms.Operator

variable {J Ω : Type} [Fintype J] [Fintype Ω]
variable {κ : Ω → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem varOpRound (A B : ∀ i : Ω, J → Matrix Unit (κ i) ℂ)
    (s : ∀ i : Ω, J → List (Matrix (κ i) (κ i) ℂ × Matrix (κ i) (κ i) ℂ))
    (X Y : ∀ i : Ω, J → Matrix (κ i) Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (he : ∀ i j, ‖A i j - B i j‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ‖p.1 - p.2‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j, ‖X i j - Y i j‖ ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P)) :
    ‖∑ i, c i • (powerVector (T i) t - powerVector (Z i) t)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) := by
  refine weighted_power_error T Z c t R P D L H hp ht ?_ hc hb hh
  intro i
  refine (arrayNorm_of_uniform_error _ _ δ hd ?_).trans hδ
  intro j
  rw [hT, hZ]
  exact (scalar_op_error _ _).trans ((opRound_chain _ _ _ _ _ M _ hm (by positivity)
    (ha i j) (he i j) (hs i j) (hy i j) (hx i j)).trans (budget i j))

theorem varEntryRound (A B : ∀ i : Ω, J → Matrix Unit (κ i) ℂ)
    (s : ∀ i : Ω, J → List (Matrix (κ i) (κ i) ℂ × Matrix (κ i) (κ i) ℂ))
    (X Y : ∀ i : Ω, J → Matrix (κ i) Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hwidth : ∀ i, (Fintype.card (κ i) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))) (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (he : ∀ i j a b, ‖A i j a b - B i j a b‖ ≤ r)
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ∀ a b, ‖p.1 a b - p.2 a b‖ ≤ r)
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j a b, ‖X i j a b - Y i j a b‖ ≤ r)
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P)) :
    ‖∑ i, c i • (powerVector (T i) t - powerVector (Z i) t)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) := by

  refine varOpRound A B s X Y T Z c t bits M R P D L H hm hp ht hc hb hh
    hT hZ ha ?_ ?_ hy ?_ δ hd budget hδ
  · exact fun i j => (entry_op_error _ _ r hr (he i j)).trans (hwidth i)
  · intro i j p h
    obtain ⟨h1,h2,h3⟩ := hs i j p h
    exact ⟨h1,h2,(entry_op_error _ _ r hr h3).trans (hwidth i)⟩
  · intro i j
    exact (entry_op_error _ _ r hr (hx i j)).trans (by simpa using hunit)

theorem varGaussian (A B : ∀ i : Ω, J → Matrix Unit (κ i) ℂ)
    (s : ∀ i : Ω, J → List (Matrix (κ i) (κ i) ℂ × Matrix (κ i) (κ i) ℂ))
    (X Y : ∀ i : Ω, J → Matrix (κ i) Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hwidth : ∀ i, (Fintype.card (κ i) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))) (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (he : ∀ i j a b, ‖A i j a b - B i j a b‖ ≤ r)
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ∀ a b, ‖p.1 a b - p.2 a b‖ ≤ r)
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j a b, ‖X i j a b - Y i j a b‖ ≤ r)
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P))
    (c' : Ω → ℂ) (radius : ℝ) (hc' : ∀ i, ‖c i - c' i‖ ≤ radius)
    (hz : ∀ i, arrayNorm (Z i) ≤ R)
    (p : (Fin t → J) → Polynomial GaussianInt) (d b : ℕ) (mass : ℝ)
    (hreal : (∑ i, c i • powerVector (T i) t) =
      traceVector (fun j => ((∑ i, c i • powerVector (T i) t) j).re))
    (heval : ∀ j, ((∑ i, c' i • powerVector (Z i) t) j).re =
      ∑ k ∈ gaussianSupport d (p j), (gaussianRealCoeff d (p j) k : ℝ) * (2 : ℝ) ^ k)
    (hmass : ∀ j, gaussianMass (p j) ≤ mass) :
    ‖(∑ i, c i • powerVector (T i) t) -
      traceVector (fun j => dyadicTrunc (gaussianSupport d (p j))
        (gaussianRealCoeff d (p j)) b)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card Ω : ℝ) * radius * R ^ t +
        Real.sqrt ((Fintype.card (Fin t → J) : ℝ) * mass ^ 2 / (2 ^ (b+1)) ^ 2) := by
  have hround := varEntryRound A B s X Y T Z c t bits M R P D L H
    hm hp ht hc hb hh hT hZ ha r hr hwidth hunit he hs hy hx δ hd budget hδ
  simp only [smul_sub, Finset.sum_sub_distrib] at hround
  let original := ∑ i, c i • powerVector (T i) t
  let approx := ∑ i, c i • powerVector (Z i) t
  let rounded := ∑ i, c' i • powerVector (Z i) t
  have hw : ‖approx - rounded‖ ≤ (Fintype.card Ω : ℝ) * radius * R ^ t := by
    unfold approx rounded
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm (i : Ω) : ‖c i • powerVector (Z i) t - c' i • powerVector (Z i) t‖ ≤
        radius * R ^ t := by
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (hc' i) ((tracePower_norm (Z i) t).trans_le
        (pow_le_pow_left₀ (arrayNorm_nonneg _) (hz i) t)) (norm_nonneg _)
          ((norm_nonneg _).trans (hc' i))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hboth : ‖original - rounded‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card Ω : ℝ) * radius * R ^ t := by
    rw [← sub_add_sub_cancel original approx rounded]
    exact (norm_add_le _ _).trans (add_le_add hround hw)
  let full := fun j => ∑ k ∈ gaussianSupport d (p j),
    (gaussianRealCoeff d (p j) k : ℝ) * (2 : ℝ) ^ k
  let cut := fun j => dyadicTrunc (gaussianSupport d (p j)) (gaussianRealCoeff d (p j)) b
  have hproj : ‖original - traceVector full‖ ≤ (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card Ω : ℝ) * radius * R ^ t := by
    have h := realProjection_bound (fun j => (original j).re) (fun j => rounded j)
    change ‖traceVector (fun j => (original j).re) - traceVector (fun j => (rounded j).re)‖ ≤
      ‖rounded - traceVector (fun j => (original j).re)‖ at h
    have hv : (fun j => (rounded j).re) = full := funext heval
    change original = traceVector (fun j => (original j).re) at hreal
    rw [← hreal, hv, norm_sub_rev rounded original] at h
    exact h.trans hboth
  change ‖original - traceVector cut‖ ≤ _
  rw [← sub_add_sub_cancel original (traceVector full) (traceVector cut)]
  refine (norm_add_le _ _).trans (add_le_add hproj ?_)
  change ‖realToArray full - realToArray cut‖ ≤ _
  rw [← realToArray_sub, realToArray_norm]
  refine le_trans ?_ (gaussianMass_truncation p d b mass
    (fun j => (gaussianReal_mass d (p j)).trans (hmass j)))
  exact Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ
    (fun j => gaussianSupport d (p j)) (fun j => gaussianRealCoeff d (p j)) b)

end Q484.MovingCompare
