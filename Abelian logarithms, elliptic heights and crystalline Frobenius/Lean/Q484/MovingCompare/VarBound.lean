import Q484.MovingCompare.RoundBound
import Q484.MovingCompare.VarFactors

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Polynomial Finset
open scoped Classical Matrix.Norms.Operator
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
variable {s d t : ℕ} {Ω : Type} [Fintype Ω]
  {κ : Ω → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

theorem varChain_sum (q : Ω → GaussianInt[X])
    (M : ∀ i : Ω, (Fin s → Fin 2) → ℕ → Matrix (κ i) (κ i) GaussianInt[X])
    (L : ∀ i : Ω, Matrix (EndIndex s d) (κ i) GaussianInt[X]) (R : ∀ i : Ω, Matrix (κ i) (EndIndex s d) GaussianInt[X])
    (a l m r : ℕ) (y : ChainEntries s d t) :
    let N := a+t*(l+s*m+r)
    let p := ∑ i, weightedChain (q i) (M i) (L i) (R i) y
    let Z := fun i => roundChain (fun w j => (M i w j).map (gaussianEval gaussianPlus m 2))
          ((L i).map (gaussianEval gaussianPlus l 2)) ((R i).map (gaussianEval gaussianPlus r 2))
    ((∑ i, gaussianEval gaussianPlus a 2 (q i) • powerVector (Z i) t) y).re =
      ∑ k ∈ gaussianSupport N p, (gaussianRealCoeff N p k : ℝ) * (2 : ℝ) ^ k := by
  intro N p Z
  rw [← gaussian_projection_two]
  apply congrArg Complex.re
  have he : gaussianEval gaussianPlus N 2 p =
      ∑ i, gaussianEval gaussianPlus N 2 (weightedChain (q i) (M i) (L i) (R i) y) := by
    simp only [p, gaussianEval, map_sum, Finset.mul_sum]
  rw [he]
  simp [N, roundChain_eval, Z, powerVector, arrayPower]

theorem varFactors
    (T : Ω → Entry s d → ℂ) (c : Ω → ℂ)
    (F : ∀ i : Ω, (Fin s → Fin 2) → ℕ → Matrix (κ i) (κ i) ℂ)
    (A : ∀ i : Ω, Matrix (EndIndex s d) (κ i) ℂ) (X : ∀ i : Ω, Matrix (κ i) (EndIndex s d) ℂ)
    (q : Ω → GaussianInt[X])
    (G : ∀ i : Ω, (Fin s → Fin 2) → ℕ → Matrix (κ i) (κ i) GaussianInt[X])
    (B : ∀ i : Ω, Matrix (EndIndex s d) (κ i) GaussianInt[X])
    (Y : ∀ i : Ω, Matrix (κ i) (EndIndex s d) GaussianInt[X])
    (a l m n b bits : ℕ) (M R P D L H r δ radius C Q err : ℝ)
    (N : ℝ) (hN : ∀ i, (Fintype.card (κ i) : ℝ) ≤ N)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (ht : ∀ i, arrayNorm (T i) + 1 ≤ R)
    (hb : (Fintype.card Ω : ℝ) ≤ (2 : ℝ) ^ D)
    (hh : (t : ℝ) * R ^ (t - 1) ≤ (2 : ℝ) ^ H)
    (hT : ∀ i, T i = roundChain (F i) (A i) (X i))
    (hr : 0 ≤ r) (hwidth : ∀ i, (Fintype.card (κ i) : ℝ) * r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (hunit : r ≤ (2 : ℝ) ^ (-(bits : ℝ)))
    (ha : ∀ i j, ‖roundLeft (A i) j‖ ≤ M)
    (hy : ∀ i j, ‖roundRight ((Y i).map (gaussianEval gaussianPlus n 2)) j‖ ≤ M)
    (he : ∀ i j k, ‖A i j k - gaussianEval gaussianPlus l 2 (B i j k)‖ ≤ r)
    (hx : ∀ i j k, ‖X i j k - gaussianEval gaussianPlus n 2 (Y i j k)‖ ≤ r)
    (hs : ∀ i w j, j < s → ‖F i w j‖ ≤ M ∧
      ‖(G i w j).map (gaussianEval gaussianPlus m 2)‖ ≤ M ∧
      ∀ u v, ‖F i w j u v - gaussianEval gaussianPlus m 2 (G i w j u v)‖ ≤ r)
    (hd : 0 ≤ δ)
    (budget : ((s : ℝ) + 2) * M ^ (s + 1) * (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ)
    (hδ : Real.sqrt (Fintype.card (Entry s d)) * δ ≤ (2 : ℝ) ^ (-P))
    (hc : ∀ i, ‖c i - gaussianEval gaussianPlus a 2 (q i)‖ ≤ radius)
    (hC : 0 ≤ C) (hq : ∀ i, gaussianMass (q i) ≤ Q)
    (hG : ∀ i w j, j < s → ∀ u v, gaussianMass (G i w j u v) ≤ C)
    (hB : ∀ i u v, gaussianMass (B i u v) ≤ C)
    (hY : ∀ i u v, gaussianMass (Y i u v) ≤ C)
    (loss : (2 : ℝ) ^ (-P + D + L + H) + (Fintype.card Ω : ℝ) * radius * R ^ t +
      Real.sqrt ((Fintype.card (ChainEntries s d t) : ℝ) *
        ((Fintype.card Ω : ℝ) * (Q * ((N * C) ^ (s + 2)) ^ t)) ^ 2 /
        (2 ^ (b+1)) ^ 2) ≤ err) :
    Nonempty (VarFactors T c t (fun y => ∑ i, weightedChain (q i) (G i) (B i) (Y i) y)
      (a+t*(l+s*m+n)) b L err) := by
  let U := fun i w j => (G i w j).map (gaussianEval gaussianPlus m 2)
  let V := fun i => (B i).map (gaussianEval gaussianPlus l 2)
  let W := fun i => (Y i).map (gaussianEval gaussianPlus n 2)
  let Z := fun i => roundChain (U i) (V i) (W i)
  let S := fun i (j : Entry s d) => roundPairs (F i (j.1 0)) (U i (j.1 0)) s
  have h1 (i) (j : Entry s d) : T i j =
      (roundLeft (A i) j * (((S i j).map Prod.fst).prod * roundRight (X i) j)) () () := by
    unfold S
    rw [hT, roundChain_contract, (roundPairs_spec (F i (j.1 0)) (U i (j.1 0)) s).2.1]
  have h2 (i) (j : Entry s d) : Z i j =
      (roundLeft (V i) j * (((S i j).map Prod.snd).prod * roundRight (W i) j)) () () := by
    unfold Z S
    rw [roundChain_contract, (roundPairs_spec (F i (j.1 0)) (U i (j.1 0)) s).2.2.1]
  have h3 (i) (j : Entry s d) : ∀ p ∈ S i j, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      ∀ u v, ‖p.1 u v - p.2 u v‖ ≤ r := by
    intro p hmem
    obtain ⟨k,hk,rfl⟩ := (roundPairs_spec (F i (j.1 0)) (U i (j.1 0)) s).2.2.2 p hmem
    exact hs i _ k hk
  have h4 (i) (j : Entry s d) : ((S i j).length + 2 : ℝ) * M ^ ((S i j).length + 1) *
      (2 : ℝ) ^ (-(bits : ℝ)) ≤ δ := by
    unfold S
    rw [(roundPairs_spec _ _ _).1]
    exact budget
  have h5 (i) (j : Entry s d) (u : Unit) (v : κ i) :
      ‖roundLeft (A i) j u v - roundLeft (V i) j u v‖ ≤ r :=
    he i (j.1 2, j.2 1) v
  have h6 (i) (j : Entry s d) (u : κ i) (v : Unit) :
      ‖roundRight (X i) j u v - roundRight (W i) j u v‖ ≤ r :=
    hx i u (j.1 1, j.2 0)
  have hz (i) : arrayNorm (Z i) ≤ R :=
    roundArray_bound (roundLeft (A i)) (roundLeft (V i)) (S i) (roundRight (X i))
      (roundRight (W i)) (T i) (Z i) bits M R P r δ hm hp (ht i) (h1 i) (h2 i)
      (ha i) hr (hwidth i) hunit (h5 i) (h3 i) (hy i) (h6 i) hd (h4 i) hδ
  refine ⟨⟨κ, fun i => roundLeft (A i), fun i => roundLeft (V i),
    S, fun i => roundRight (X i), fun i => roundRight (W i), Z, bits, M, R, P, D, H, hm,
    hp, ht, hb, hh, h1, h2, ha, r, hr, hwidth, hunit, h5, h3, hy, h6, δ, hd, h4, hδ,
    fun i => gaussianEval gaussianPlus a 2 (q i), radius, hc, hz,
    (Fintype.card Ω : ℝ) * (Q * ((N * C) ^ (s + 2)) ^ t),
    varChain_sum q G B Y a l m n, ?_, loss⟩⟩
  intro y
  refine (gaussianMass_sum univ (fun i => weightedChain (q i) (G i) (B i) (Y i) y)).trans ?_
  have h (i : Ω) : gaussianMass (weightedChain (q i) (G i) (B i) (Y i) y) ≤
      Q * ((N * C) ^ (s + 2)) ^ t :=
    (weightedChain_mass (q i) (G i) (B i) (Y i) C hC (hG i) (hB i) (hY i) y).trans
      (mul_le_mul (hq i)
        (pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hN i) hC) _) _)
        (by positivity) ((gaussianMass_nonneg _).trans (hq i)))
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

end
end Q484.MovingCompare

