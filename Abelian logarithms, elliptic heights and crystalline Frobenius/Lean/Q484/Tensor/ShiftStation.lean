import Q484.Tensor.Station
import Q484.Local.PolynomialLift

namespace Q484.Tensor
open scoped NumberField
open IsDedekindDomain MvPolynomial Q484.Smooth Q484.Local

theorem jointShiftPairs {K V I T : Type*} [Field K] [NumberField K] [Fintype I] [DecidableEq I]
    (J : V → Type*) [∀ v, Fintype (J v)] (F : V → Type*)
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
    (A : ∀ v, Matrix I (J v) (F v)) (B : ∀ v, Matrix (J v) I (F v))
    (factor : ∀ v, E v = A v * B v) (dim : ∀ v, Fintype.card (J v) ≤ (E v).rank)
    (ha : ∀ v i k, ‖A v i k‖ ≤ (2 : ℝ) ^ H)
    (hb : ∀ v k j, ‖B v k j‖ ≤ (2 : ℝ) ^ H) :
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
        (Fintype.card (J v) : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        let shifted := sample v * (correction v).map C + ((lift v).map (algebraMap K (F v))).map C
        ∀ i j, localPair size ((2 : ℝ) ^ (-40 * P)) (Lop v i j)
          (eval (x v) (shifted i j)) := by
  intro L e u fw
  obtain ⟨lift, D, hD, hnorm, hclear, harch, err⟩ :=
    joint_polynomial_replacement J F ultra p H P disc w hw prime compatible Lop original
      correction sample x size hs hl ht E he A B factor dim ha hb fw
  refine ⟨lift, D, hD, hnorm, hclear, harch, fun v => ⟨(err v).1, ?_⟩⟩
  intro shifted i j
  exact ⟨hl v i j, (err v).2.2 i j, (err v).2.1 i j⟩

variable {I T K F W U : Type*} [Fintype I] [DecidableEq I]
  [Field K] [NormedField F] [Algebra K F]

noncomputable def shiftPolynomial (sample : Matrix I I (MvPolynomial T F))
    (correction : Matrix I I F) (lift : Matrix I I K) : Matrix I I (MvPolynomial T F) :=
  sample * correction.map C + (lift.map (algebraMap K F)).map C

/-- Each word has a list of station letters followed by one final letter. -/
theorem shiftStation (ultra : ∀ a b : F, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (s : Finset W) (w : W → F) (c : Matrix I I F)
    (letters : W → List U) (last : W → U)
    (Lop correction : U → Matrix I I F) (sample : U → Matrix I I (MvPolynomial T F))
    (lift : U → Matrix I I K) (x : T → F) (P B : ℝ) (n : ℕ)
    (hB : 1 ≤ B) (hw : ∀ k ∈ s, ‖w k‖ ≤ B)
    (hc : ∀ i j, ‖c i j‖ ≤ B * B ^ (n+1)) (hl : ∀ k ∈ s, (letters k).length ≤ n)
    (hp : ∀ u i j, localPair B ((2 : ℝ) ^ (-40 * P)) (Lop u i j)
      (eval x ((shiftPolynomial (sample u) (correction u) (lift u)) i j))) :
    let S := fun u => shiftPolynomial (sample u) (correction u) (lift u)
    ∀ i j, localPair (B * B ^ (n+1)) (B * ((2 : ℝ) ^ (-40 * P) * B ^ n))
      (c i j + ∑ k ∈ s, w k * (((letters k).map Lop).prod * Lop (last k)) i j)
      (eval x (C (c i j) + ∑ k ∈ s, C (w k) *
        (((letters k).map S).prod * S (last k)) i j)) := by
  intro S i j
  refine stationLocalPair ultra s w c (fun k => (letters k).map S) (fun k => S (last k))
    (fun k => (letters k).map Lop) (fun k => Lop (last k)) x
    (δ := (2 : ℝ) ^ (-40 * P)) (n := n) hB (by positivity) hw hc
    (fun k hk => by simpa using hl k hk) ?_ (fun k _ => hp (last k)) i j
  intro k _
  induction letters k with
  | nil => exact .nil
  | cons u us ih => exact .cons (hp u) ih

end Q484.Tensor

