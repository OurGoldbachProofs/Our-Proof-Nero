import Q484.Curve.StollSchemeSumActual
import Q484.Curve.StollAugmented
import Q484.Curve.AugmentedTangent
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local Matrix
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {k K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K]
    {n : ℕ}

theorem stoll_kill_image (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A R Y : AbelianVariety k) (chart : A.parameters (Fin n))
    (H : StollSubgroups A → AbelianVariety k)
    (inc : ∀ i, (H i).variety ⟶ A.variety) [∀ i, IsMonHom (inc i)] [∀ i, IsClosedImmersion (inc i).left]
    (rep : ∀ i, subgroupPoints (H i) A (inc i) = i.val)
    (π : A.variety ⟶ Y.variety) [IsMonHom π] (W : Submodule K (Fin n → K))
    (kill : ∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) chart, algebraMap k K ∘ v ∈ W) →
      subgroupPoints (H i) A (inc i) ≤ (mapPoints A Y π).ker)
    (f : R.variety ⟶ A.variety) [IsMonHom f]
    (inside : ∀ v ∈ subgroupLie R A f chart, algebraMap k K ∘ v ∈ W) :
    ∀ z, mapPoints A Y π (mapPoints R A f z) = 0 := by
  letI := R.points_connected
  have im : IsClosed (subgroupPoints R A f : Set A.points) := by
    have e : (subgroupPoints R A f : Set A.points) = Set.range (stollCurvePoints R.variety A f) := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.toMul,rfl⟩
      · rintro ⟨y,rfl⟩
        exact ⟨Additive.ofMul y,rfl⟩
    rw [e]
    exact stoll_points_closed R.variety A f
  have con : IsConnected (subgroupPoints R A f : Set A.points) :=
    isConnected_range (show Continuous (mapPoints R A f) from
      pointZariski_continuous R.variety A.variety f)
  let j : StollSubgroups A := ⟨subgroupPoints R A f,im,con⟩
  have eq : subgroupPoints (H j) A (inc j) = subgroupPoints R A f := rep j
  have lie := (stoll_scheme_sum_lie K p (fun S {_} D h log hn => log_span_actual S p D h log hn)
    A R R (H j) chart f f (inc j) (by rw [sup_idem,eq])).1
  rw [sup_idem] at lie
  have sub := kill j (by rw [lie]; exact inside)
  rw [eq] at sub
  exact fun z => sub (show mapPoints R A f z ∈ subgroupPoints R A f from ⟨z,rfl⟩)

end Q484.Curve
