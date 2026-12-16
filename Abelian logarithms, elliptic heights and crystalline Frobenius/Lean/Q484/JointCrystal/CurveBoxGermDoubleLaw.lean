import Q484.JointCrystal.CurveBoxGermDouble

namespace Q484.JointCrystal
open Filter Q484.Crystal
set_option maxHeartbeats 1800000

theorem curveBoxGermDoubleLaw {K G : Type*} [Field K] [CharZero K] [DecidableEq K]
    [AddCommGroup G] (W : WeierstrassCurve.Affine K) [Infinite W.Point]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (π : G →+ W.Point) (sur : Function.Surjective π) (b : G → K)
    (add : ∀ P Q : G, π P ≠ 0 → π Q ≠ 0 →
      affineCoords W (π P) false ≠ affineCoords W (π Q) false →
      b (P+Q) = b P + b Q - curveBoxSlope W (π P) (π Q))
    (x : G) (hp : π x ≠ 0) (neg : π x ≠ -π x) :
    b (x+x) = b x + b x - curveBoxTangent W (π x) := by
  have avoid (a : W.Point) : ∀ᶠ R : W.Point in cofinite, R ≠ a :=
    (Set.finite_singleton a).eventually_cofinite_notMem
  have good (P : W.Point) (hn : P ≠ 0) : ∀ᶠ R : W.Point in cofinite,
      R ≠ 0 ∧ affineCoords W P false ≠ affineCoords W R false := by
    filter_upwards [avoid 0,avoid P,avoid (-P)] with R hr ne no
    exact ⟨hr,trace_slope_coordinate W P R hn hr ne no⟩
  have h2 : π (x+x) ≠ 0 := by
    rw [map_add]
    exact fun e => neg (eq_neg_of_add_eq_zero_left e)
  have inj : Function.Injective (fun R : W.Point => π x+R) := fun _ _ h => add_left_cancel h
  obtain ⟨R,eq,hr,hs,ht⟩ := ((curveBoxGermDouble W h₁ h₂ h₃ (π x) hp neg).and
    ((good _ hp).and ((good _ h2).and (inj.tendsto_cofinite.eventually (good _ hp))))).exists
  obtain ⟨y,rfl⟩ := sur R
  change π x + π y ≠ 0 ∧ affineCoords W (π x) false ≠ affineCoords W (π x + π y) false at ht
  rw [← map_add] at ht
  have e := add x (x+y) hp ht.1 ht.2
  rw [← add_assoc,add (x+x) y h2 hs.1 hs.2,add x y hp hr.1 hr.2,map_add,map_add] at e
  linear_combination e - eq

end Q484.JointCrystal
