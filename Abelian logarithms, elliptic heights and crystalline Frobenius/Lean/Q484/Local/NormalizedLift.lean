import Q484.Local.JointLift
import Q484.Local.PlaceNorm
import Q484.Local.LiftBall

namespace Q484.Local

open IsDedekindDomain

/-- Lines 1000–1015. A single common denominator, and rank and error
at each receiving place. FW is invoked with one target at a time. -/
theorem normalized_joint_lift {K V I : Type*} [Field K] [NumberField K] [Fintype I]
    (J : V → Type*) [∀ v, Fintype (J v)] (F : V → Type*)
    [∀ v, NormedField (F v)] [∀ v, Algebra K (F v)]
    (ultra : ∀ v, ∀ x y : F v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (p : ℕ) [hp : Fact p.Prime] [∀ v, NormedAlgebra ℚ_[p] (F v)] (H P disc : ℝ)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1)
    (prime : V → HeightOneSpectrum (NumberField.RingOfIntegers K))
    (compatible : ∀ v (x : K), ‖algebraMap K (F v) x‖ ≤ 1 →
      (prime v).valuation K x ≤ 1)
    (E : ∀ v, Matrix I I (F v))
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
      (∀ v i j, IsIntegral ℤ ((p : K) ^ (2 * e) * lift v i j)) ∧
      (∀ v i j (σ : K →+* ℂ), ‖σ (lift v i j)‖ ≤
        (Fintype.card (J v) : ℝ) * (Real.exp disc * (p : ℝ) ^ u / (p : ℝ) ^ e) ^ 2) ∧
      ∀ v, ((lift v).map (algebraMap K (F v))).rank ≤ (E v).rank ∧
        ∀ i j, ‖(E v - (lift v).map (algebraMap K (F v))) i j‖ ≤ (2 : ℝ) ^ (-40 * P) := by
  intro L e u fw
  obtain ⟨hL, hn, hlog⟩ := joint_place_norm p F
  exact joint_lift J F ultra p e hp.out.pos L P disc hL w hw hn hlog E A B factor dim
    (fun v i k => liftScaleIntegral hL (hlog v) (ha v i k))
    (fun v k j => liftScaleIntegral hL (hlog v) (hb v k j))
    (integral_one_ball F p u w disc prime compatible ultra
      (fun v => (hn v).le.trans (inv_le_one_of_one_le₀
        (by exact_mod_cast hp.out.one_le))) fw)

end Q484.Local
