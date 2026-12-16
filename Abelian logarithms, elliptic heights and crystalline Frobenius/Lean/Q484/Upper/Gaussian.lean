import Q484.Upper.PowerApprox
import Q484.Spectral.EntryRound
import Q484.Spectral.GaussianMass
import Q484.Spectral.SampleTraceRound

namespace Q484.Upper
open Q484.Spectral Q484.Criterion
open scoped Matrix.Norms.Operator

variable {J Ω : Type} [Fintype J] [Fintype Ω]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem gaussian_rounding (A B : Ω → J → Matrix Unit κ ℂ)
    (s : Ω → J → List (Matrix κ κ ℂ × Matrix κ κ ℂ))
    (X Y : Ω → J → Matrix κ Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hwidth : (Fintype.card κ : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))) (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (he : ∀ i j a b, ‖A i j a b - B i j a b‖ ≤ r)
    (hs : ∀ i j, ∀ p ∈ s i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ∀ a b, ‖p.1 a b - p.2 a b‖ ≤ r)
    (hy : ∀ i j, ‖Y i j‖ ≤ M)
    (hx : ∀ i j a b, ‖X i j a b - Y i j a b‖ ≤ r)
    (δ : ℝ) (hd : 0 ≤ δ)
    (budget : ∀ i j, ((s i j).length + 2 : ℝ) * M ^ ((s i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card J) * δ ≤ (2 : ℝ) ^ (-P))
    (p : (Fin t → J) → Polynomial GaussianInt) (d b : ℕ) (mass : ℝ)
    (hreal : (∑ i, c i • powerVector (T i) t) =
      traceVector (fun j => ((∑ i, c i • powerVector (T i) t) j).re))
    (heval : ∀ j, ((∑ i, c i • powerVector (Z i) t) j).re =
      ∑ k ∈ gaussianSupport d (p j), (gaussianRealCoeff d (p j) k : ℝ) * (2 : ℝ) ^ k)
    (hmass : ∀ j, gaussianMass (p j) ≤ mass) :
    ‖(∑ i, c i • powerVector (T i) t) -
      traceVector (fun j => dyadicTrunc (gaussianSupport d (p j))
        (gaussianRealCoeff d (p j)) b)‖ ≤
      (2 : ℝ) ^ (-P + D + L + H) +
        Real.sqrt ((Fintype.card (Fin t → J) : ℝ) * mass ^ 2 / (2 ^ (b+1)) ^ 2) := by
  have hround := entryRound_weighted_power A B s X Y T Z c t bits M R P D L H
    hm hp ht hc hb hh hT hZ ha r hr hwidth hunit he hs hy hx δ hd budget hδ
  simp only [smul_sub, Finset.sum_sub_distrib] at hround
  let original := ∑ i, c i • powerVector (T i) t
  let rounded := ∑ i, c i • powerVector (Z i) t
  let full := fun j => ∑ k ∈ gaussianSupport d (p j),
    (gaussianRealCoeff d (p j) k : ℝ) * (2 : ℝ) ^ k
  let cut := fun j => dyadicTrunc (gaussianSupport d (p j)) (gaussianRealCoeff d (p j)) b
  have hproj : ‖original - traceVector full‖ ≤ (2 : ℝ) ^ (-P + D + L + H) := by
    have h := realProjection_bound (fun j => (original j).re) (fun j => rounded j)
    change ‖traceVector (fun j => (original j).re) - traceVector (fun j => (rounded j).re)‖ ≤
      ‖rounded - traceVector (fun j => (original j).re)‖ at h
    have hv : (fun j => (rounded j).re) = full := funext heval
    change original = traceVector (fun j => (original j).re) at hreal
    rw [← hreal, hv, norm_sub_rev rounded original] at h
    exact h.trans hround
  change ‖original - traceVector cut‖ ≤ _
  rw [← sub_add_sub_cancel original (traceVector full) (traceVector cut)]
  refine (norm_add_le _ _).trans (add_le_add hproj ?_)
  change ‖realToArray full - realToArray cut‖ ≤ _
  rw [← realToArray_sub, realToArray_norm]
  refine le_trans ?_ (gaussianMass_truncation p d b mass
    (fun j => (gaussianReal_mass d (p j)).trans (hmass j)))
  exact Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ
    (fun j => gaussianSupport d (p j)) (fun j => gaussianRealCoeff d (p j)) b)

theorem gaussian_rounding_weights (A B : Ω → J → Matrix Unit κ ℂ)
    (s : Ω → J → List (Matrix κ κ ℂ × Matrix κ κ ℂ))
    (X Y : Ω → J → Matrix κ Unit ℂ) (T Z : Ω → J → ℂ) (c : Ω → ℂ)
    (t bits : ℕ) (M R P D L H : ℝ) (hm : 0 ≤ M) (hp : 0 ≤ P)
    (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hc : ∀ i, ‖c i‖ ≤ (2 : ℝ) ^ L)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i j, T i j = (A i j * (((s i j).map Prod.fst).prod * X i j)) () ())
    (hZ : ∀ i j, Z i j = (B i j * (((s i j).map Prod.snd).prod * Y i j)) () ())
    (ha : ∀ i j, ‖A i j‖ ≤ M)
    (r : ℝ) (hr : 0 ≤ r) (hwidth : (Fintype.card κ : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ))) (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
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
  have hround := entryRound_weighted_power A B s X Y T Z c t bits M R P D L H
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

end Q484.Upper


