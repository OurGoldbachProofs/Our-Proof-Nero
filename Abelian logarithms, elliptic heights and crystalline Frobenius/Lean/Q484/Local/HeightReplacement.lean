import Q484.Local.LiftEnvelope
import Q484.Local.BaseCorrection
namespace Q484.Local
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth
theorem bounded_replacement_height {K V I T : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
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
    (raw : Matrix I I (MvPolynomial T K)) (U : Matrix I I K) (Hraw HU : ℝ)
    (hraw : jointEnvelope (K := K) (fun x => ∃ i j d, (raw i j).coeff d = x) Hraw)
    (hU : jointEnvelope (K := K) (fun x => ∃ i j, U i j = x) HU)
    (baseP : ∀ v, sample v = raw.map (MvPolynomial.map (algebraMap K (F v))))
    (baseU : ∀ v, correction v = U.map (algebraMap K (F v)))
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
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let out : Matrix I I (MvPolynomial T K) := raw * U.map C + (lift v).map C
        jointEnvelope (K := K) (fun z => ∃ i j d, (out i j).coeff d = z)
          (Hraw + HU + (2 * (e : ℝ) * Real.log p +
            Real.log (max 1 (((E v).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2))) +
            Real.log ((Fintype.card I : ℝ) + 1)) ∧
        let shifted := out.map (MvPolynomial.map (algebraMap K (F v)))
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro L e u fw
  obtain ⟨lift,D,hd,_,_,clear,arch,res⟩ :=
    bounded_polynomial_replacement_principal (K := K) F ultra p H P disc w hw prime
      compatible Lop original correction sample x size hs hl ht E he hH hsize hcorrected fw
  refine ⟨lift, fun v => ⟨(res v).1, ?_⟩⟩
  intro out
  refine ⟨replacement_output_height p e hp.out.pos raw U lift D hd clear
    (fun v => ((E v).rank : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2)
    arch Hraw HU hraw hU v, ?_⟩
  have h := (res v).2
  rw [baseP v, baseU v, ← base_correction_map] at h
  exact h
end Q484.Local
