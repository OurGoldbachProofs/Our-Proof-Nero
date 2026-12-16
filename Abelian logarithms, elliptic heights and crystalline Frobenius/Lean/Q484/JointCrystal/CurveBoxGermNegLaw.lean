import Q484.JointCrystal.CurveBoxGermSlope

namespace Q484.JointCrystal
open Filter Q484.Crystal
set_option maxHeartbeats 1800000

theorem curveBoxGermNegLaw {K G : Type*} [Field K] [CharZero K] [DecidableEq K]
    [AddCommGroup G] (W : WeierstrassCurve.Affine K) [Infinite W.Point]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : G →+ W.Point) (sur : Function.Surjective π) (b : G → K)
    (add : ∀ P Q : G, π P ≠ 0 → π Q ≠ 0 →
      affineCoords W (π P) false ≠ affineCoords W (π Q) false →
      b (P+Q) = b P + b Q - curveBoxSlope W (π P) (π Q))
    (x : G) (hp : π x ≠ 0) : b (-x) = -b x := by
  have avoid (a : W.Point) : ∀ᶠ R : W.Point in cofinite, R ≠ a :=
    (Set.finite_singleton a).eventually_cofinite_notMem
  have good (P : W.Point) (hn : P ≠ 0) : ∀ᶠ R : W.Point in cofinite,
      R ≠ 0 ∧ affineCoords W P false ≠ affineCoords W R false := by
    filter_upwards [avoid 0,avoid P,avoid (-P)] with R hr ne no
    exact ⟨hr,trace_slope_coordinate W P R hn hr ne no⟩
  have inj : Function.Injective (fun R : W.Point => π x+R) := fun _ _ h => add_left_cancel h
  have hn : π (-x) ≠ 0 := by rwa [map_neg,neg_ne_zero]
  obtain ⟨R,eq,hr,ht⟩ := ((curveBoxGermSlopeNeg W h₁ h₂ h₃ (π x) hp).and
    ((good _ hp).and (inj.tendsto_cofinite.eventually (good _ hn)))).exists
  obtain ⟨y,rfl⟩ := sur R
  change π x + π y ≠ 0 ∧ affineCoords W (π (-x)) false ≠ affineCoords W (π x + π y) false at ht
  rw [← map_add] at ht
  have e := add (-x) (x+y) hn ht.1 ht.2
  rw [neg_add_cancel_left,add x y hp hr.1 hr.2,map_neg,map_add] at e
  linear_combination eq - e

end Q484.JointCrystal