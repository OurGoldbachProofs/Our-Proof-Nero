import Q484.CompareFull.ReceiveLiftCost
import Q484.MixedFull.LiftSample
import Q484.AddChange.LetterSum
namespace Q484.CompareFull
open Q484.Local Q484.Mixed MvPolynomial
set_option maxHeartbeats 1800000
theorem receiveLift {F I V R W Z : Type} [Field F] [NumberField F] [Fintype I]
    {p : ℕ} {P H L budget cost : ℝ}
    (hp : 1 < p) (hL : 1 ≤ L) (hH : H ≤ L) (ht : ballThreshold F ≤ L)
    (hi : Real.log (Fintype.card I : ℝ) ≤ L) (hP : P ≤ L) (hc : cost ≤ L)
    (hb : (100 + 8*Real.log p)*L ≤ budget*Real.log 2)
    (places : Finset Z) (π : Z → Equiv.Perm I)
    (raw : R × W → Matrix I I (MvPolynomial V F))
    (U : Matrix I I F) (lift : Z → R × W → Matrix I I F)
    (arch : ∀ u (σ : F →+* ℂ) i j d,
      ‖σ (((raw u * U.map C : Matrix I I (MvPolynomial V F)) i j).coeff d)‖ ≤ (2:ℝ)^L) :
    let e := ⌈H / (Real.log p / Real.log 2)⌉₊
    let m := 2 * e + ⌈40 * P / (Real.log p / Real.log 2)⌉₊ + 1
    let X := (Fintype.card I : ℝ)*(Real.exp (ballThreshold F)*(p:ℝ)^m/(p:ℝ)^e)^2
    let replacement := fun v u => rightGrid (π v) (raw u) U (lift v u)
    (∀ (v : ↥places) u i j (σ : F →+* ℂ), ‖σ (lift v.val u i j)‖ ≤ X) →
    jointEnvelope (K := F) (fun z => ∃ s : ↥places × (R × W), ∃ i j d,
      (replacement s.1.val s.2 i j).coeff d = z)
      (cost + (2*(e:ℝ)*Real.log p + Real.log (max 1 X)) + Real.log 2) →
    jointEnvelope (K := F) (fun z => ∃ v ∈ places, ∃ r w i j d,
      (replacement v (r,w) i j).coeff d = z) (budget*Real.log 2) ∧
    ∀ v ∈ places, ∀ (σ : F →+* ℂ) r w i j d,
      ‖σ ((replacement v (r,w) i j).coeff d)‖ ≤ (2:ℝ)^budget := by
  intro e m X replacement hLift hJoint
  have bounds := receiveLiftCost hp hL hH ht hi hP hc hb
  refine ⟨hJoint.mono ?_ bounds.1, ?_⟩
  · rintro z ⟨v,hv,r,w,i,j,d,h⟩
    exact ⟨(⟨v,hv⟩,(r,w)), i,j,d,h⟩
  · intro v hv σ r w i j d
    exact (liftSample_arch (π v) (raw (r,w)) U (lift v (r,w)) σ (2^L) X
      (by unfold X; positivity) (arch _ σ) (fun a b => hLift ⟨v,hv⟩ (r,w) a b σ) i j d).trans bounds.2
#print axioms receiveLift
end Q484.CompareFull
