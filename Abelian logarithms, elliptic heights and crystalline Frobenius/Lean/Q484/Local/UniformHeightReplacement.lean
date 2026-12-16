import Q484.Local.FamilyEnvelope
import Q484.Local.CorrectedEnvelope
import Q484.Local.BaseCorrection
namespace Q484.Local
open scoped NumberField
open NumberField IsDedekindDomain MvPolynomial Q484.Smooth
theorem uniform_replacement_height {K V I T : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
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
    (raw : V → Matrix I I (MvPolynomial T K)) (U : V → Matrix I I K)
    (B t c : ℕ) (b : FinitePlace K → ℝ) (a : InfinitePlace K → ℝ)
    (X Y A Hbudget : ℝ) (hx : 0 ≤ X) (ha : 0 ≤ A)
    (hc : 1 + c * (X * (Y + 1)) ≤ (2 : ℝ) ^ A)
    (hb : ∀ w, 0 ≤ b w) (ha' : ∀ w, 0 ≤ a w)
    (hbudget : ∀ s, coefficientCost s b a ≤ Hbudget)
    (hfin : ∀ (w : FinitePlace K) v i j (d : T →₀ ℕ),
      w ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j) ≤
        max (w ((2 : K) ^ B))⁻¹ ((2 : ℝ) ^ b w * (w ((t.factorial : K) ^ c))⁻¹))
    (hinf : ∀ (w : InfinitePlace K) v i j (d : T →₀ ℕ),
      ‖w.embedding ((((raw v).map (fun p => p.coeff d)) * U v : Matrix I I K) i j)‖ ≤
        (2 : ℝ) ^ a w + c * (X * ((2 : ℝ) ^ a w * Y + 1)))
    (baseP : ∀ v, sample v = (raw v).map (MvPolynomial.map (algebraMap K (F v))))
    (baseU : ∀ v, correction v = (U v).map (algebraMap K (F v)))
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
      jointEnvelope (K := K) (fun z => ∃ v i j d,
        ((raw v * (U v).map C + (lift v).map C : Matrix I I (MvPolynomial T K)) i j).coeff d = z)
        ((B + Hbudget + Real.log ((t.factorial : ℝ) ^ c) / Real.log 2 + A) * Real.log 2 +
          (2 * (e : ℝ) * Real.log p + Real.log (max 1 ((Fintype.card I : ℝ) *
            (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2))) + Real.log 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let out : Matrix I I (MvPolynomial T K) := raw v * (U v).map C + (lift v).map C
        let shifted := out.map (MvPolynomial.map (algebraMap K (F v)))
        (∀ i j, ‖Lop v i j - eval (x v) (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval (x v) (shifted i j)‖ ≤ size := by
  intro L e u fw
  obtain ⟨lift,D,hd,_,_,clear,arch,res⟩ :=
    bounded_polynomial_replacement_principal (K := K) F ultra p H P disc w hw prime
      compatible Lop original correction sample x size hs hl ht E he hH hsize hcorrected fw
  have hcorr := corrected_family_envelope raw U B t c b a X Y A Hbudget hx ha hc hb ha'
    hbudget hfin hinf
  have hlift := family_lift_envelope p e hp.out.pos lift D hd clear E
    (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) arch
  refine ⟨lift, family_corrected_envelope (fun v => raw v * (U v).map C) lift _ _
    hcorr hlift, fun v => ⟨(res v).1, ?_⟩⟩
  have h := (res v).2
  rw [baseP v, baseU v, ← base_correction_map] at h
  exact h
end Q484.Local

