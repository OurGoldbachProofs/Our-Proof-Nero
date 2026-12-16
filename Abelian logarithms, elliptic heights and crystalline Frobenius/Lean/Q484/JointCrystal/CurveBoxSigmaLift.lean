import Q484.JointCrystal.CurveBoxSigmaLie
import Q484.JointCrystal.CurveBoxSigmaExtend

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 2400000

theorem curveBoxSigmaLift {K L V : Type*} [Field K] [DecidableEq K]
    [AddCommGroup L] [Infinite L] [AddCommGroup V]
    (W : WeierstrassCurve.Affine K) (l : L →+ W.Point) (hl : Function.Injective l)
    (b : V → K) (π : V →+ W.Point) (κ : K →+ V)
    (hp : Function.Surjective π) (hk : ∀ t, π (κ t) = 0)
    (hex : ∀ x, π x = 0 → ∃ t, κ t = x)
    (vertical : ∀ x, π x ≠ 0 → ∀ t, b (x + κ t) = b x + t)
    (add : ∀ x y, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y))
    (ζ : L → K)
    (law : ∀ z q, l z ≠ 0 → l q ≠ 0 → l z ≠ l q → l z ≠ -l q →
      ζ (z+q) - ζ q - ζ z = curveBoxSlope W (l z) (l q)) :
    ∃ j : L →+ V, (∀ z, π (j z) = l z) ∧
      ∀ z, l z ≠ 0 → ∀ t, b (j z + κ t) = t - ζ z := by
  classical
  have sep (x y : V) (hx : π x ≠ 0) (h : π x = π y) (he : b x = b y) : x = y := by
    obtain ⟨u,hu⟩ := hex (y-x) (by rw [map_sub,h,sub_self])
    have e : y = x + κ u := by rw [hu]; abel
    rw [e,vertical x hx] at he
    have n : u = 0 := add_left_cancel ((add_zero (b x)).trans he).symm
    rw [e,n,map_zero,add_zero]
  have make (z : L) : ∃ y, π y = l z ∧ (z = 0 → y = 0) ∧
      (l z ≠ 0 → b y = -ζ z) := by
    by_cases h : z = 0
    · subst z
      exact ⟨0,by simp,fun _ => rfl,fun g => (g (map_zero l)).elim⟩
    obtain ⟨y,hy⟩ := hp (l z)
    refine ⟨y + κ (-ζ z - b y),by rw [map_add,hk,add_zero,hy],fun g => (h g).elim,?_⟩
    intro g
    rw [vertical _ (hy.trans_ne g)]
    abel
  choose j proj zero val using make
  have addj : ∀ x y, j (x+y) = j x + j y := by
    apply curveBoxSigmaExtendAlong l hl j (zero 0 rfl)
    intro x y hx hy ne op
    exact curveBoxSigmaLie W l b π j 0 ζ sep add proj (by simpa using val)
      x y hx hy (trace_slope_coordinate W _ _ hy hx ne op).symm (law x y hx hy ne op)
  refine ⟨{toFun := j, map_zero' := zero 0 rfl, map_add' := addj},proj,?_⟩
  intro z hz t
  change b (j z + κ t) = _
  rw [vertical _ ((proj z).trans_ne hz),val z hz]
  abel

end Q484.JointCrystal


