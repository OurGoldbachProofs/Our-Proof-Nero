import Q484.Local.PolynomialLift
import Q484.Local.Factorization
import Q484.Local.RankMinor
import Q484.Local.CorrectionSize

namespace Q484.Local
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth

theorem bounded_polynomial_replacement {K V I T : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Nonempty I] (F : V → Type*)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (Lop original correction : ∀ v, Matrix I I (F v))
    (sample : ∀ v, Matrix I I (MvPolynomial T (F v))) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (ht : ∀ v i j, ‖(original v - (sample v).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P))
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = Lop v - original v + (sample v).map (eval (x v)) * (1 - correction v))
    (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H)
    (hcorrected : ∀ v i j, ‖((sample v).map (eval (x v)) * correction v) i j‖ ≤ (2 : ℝ) ^ H)
    :
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K,
      ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((E v).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let shifted := sample v * (correction v).map C + ((lift v).map (algebraMap K (F v))).map C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro L e u fw
  have hE (v : V) : ∀ i j, ‖E v i j‖ ≤ (2 : ℝ) ^ H := by
    rw [he v]
    exact correction_size (ultra v) _ _ _ _ _ (fun i j => (hl v i j).trans hsize)
      (hcorrected v) (fun i j => (ht v i j).trans (hs.trans hsize))
  have fact (v : V) : ∃ (c : Fin (E v).rank → I) (B : Matrix (Fin (E v).rank) I (F v)),
      E v = (E v).submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
    obtain ⟨r, c, hd⟩ := exists_rank_minor (E v)
    exact maximumMinorFactorization (E v) (by simp) r c hd
  choose c B hfact using fact
  have hpow : (1 : ℝ) ≤ 2 ^ H := Real.one_le_rpow (by norm_num) hH
  simpa only [Fintype.card_fin] using
    (joint_polynomial_replacement (K := K) (fun v => Fin (E v).rank) F ultra p H P disc
      w hw prime compatible Lop original correction sample x size hs hl ht E he
      (fun v => (E v).submatrix id (c v)) B (fun v => (hfact v).1)
      (fun v => by simp) (fun v i k => hE v i (c v k))
      (fun v k j => ((hfact v).2 k j).trans hpow) fw)

theorem bounded_polynomial_replacement_principal {K V I T : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    [Nonempty I] (F : V → Type*)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (Lop original correction : ∀ v, Matrix I I (F v))
    (sample : ∀ v, Matrix I I (MvPolynomial T (F v))) (x : ∀ v, T → F v)
    (size : ℝ) (hs : (2 : ℝ) ^ (-40 * P) ≤ size)
    (hl : ∀ v i j, ‖Lop v i j‖ ≤ size)
    (ht : ∀ v i j, ‖(original v - (sample v).map (eval (x v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P))
    (E : ∀ v, Matrix I I (F v))
    (he : ∀ v, E v = Lop v - original v + (sample v).map (eval (x v)) * (1 - correction v))
    (hH : 0 ≤ H) (hsize : size ≤ (2 : ℝ) ^ H)
    (hcorrected : ∀ v i j, ‖((sample v).map (eval (x v)) * correction v) i j‖ ≤ (2 : ℝ) ^ H)
    :
    let L := Real.log p / Real.log 2
    let e := ⌈H / L⌉₊
    let u := 2 * e + ⌈40 * P / L⌉₊ + 1
    (∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, (∀ l : HeightOneSpectrum (NumberField.RingOfIntegers K),
        l ≠ prime v → l.valuation K x ≤ 1) ∧
        ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R) →
    ∃ lift : V → Matrix I I K,
      ∃ D : Ideal (𝓞 K), D = Ideal.span {(↑(p ^ (2 * e)) : 𝓞 K)} ∧ D ≠ ⊥ ∧ normalizedLogNorm D = (2 * (e : ℝ)) * Real.log p ∧
      (∀ v i j, IdealClears D (lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        ((E v).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let shifted := sample v * (correction v).map C + ((lift v).map (algebraMap K (F v))).map C
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro L e u fw
  have hE (v : V) : ∀ i j, ‖E v i j‖ ≤ (2 : ℝ) ^ H := by
    rw [he v]
    exact correction_size (ultra v) _ _ _ _ _ (fun i j => (hl v i j).trans hsize)
      (hcorrected v) (fun i j => (ht v i j).trans (hs.trans hsize))
  have fact (v : V) : ∃ (c : Fin (E v).rank → I) (B : Matrix (Fin (E v).rank) I (F v)),
      E v = (E v).submatrix id c * B ∧ ∀ i j, ‖B i j‖ ≤ 1 := by
    obtain ⟨r, c, hd⟩ := exists_rank_minor (E v)
    exact maximumMinorFactorization (E v) (by simp) r c hd
  choose c B hfact using fact
  have hpow : (1 : ℝ) ≤ 2 ^ H := Real.one_le_rpow (by norm_num) hH
  simpa only [Fintype.card_fin] using
    (joint_polynomial_replacement_principal (K := K) (fun v => Fin (E v).rank) F ultra p H P disc
      w hw prime compatible Lop original correction sample x size hs hl ht E he
      (fun v => (E v).submatrix id (c v)) B (fun v => (hfact v).1)
      (fun v => by simp) (fun v i k => hE v i (c v k))
      (fun v k j => ((hfact v).2 k j).trans hpow) fw)

end Q484.Local



