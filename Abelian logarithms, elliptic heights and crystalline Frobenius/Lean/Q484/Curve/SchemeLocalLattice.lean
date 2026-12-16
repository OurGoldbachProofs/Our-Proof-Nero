import Q484.Curve.GroupInverse
import Q484.Curve.OpenLogLattice
import Q484.Curve.TransferIndex
import Q484.Geometry.ProperCompact
import Q484.Rank.AmbientAbelian

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] AbelianVariety.ambientTopology

set_option maxHeartbeats 1000000 in
theorem schemeLocalLattice (A : AbelianVariety ℚ) (C : A.parameters (Fin 1))
    (good : A.goodParameters C)
    {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [ProperSpace K] [NormedAlgebra ℚ_[2] K] [FiniteDimensional ℚ_[2] K]
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {n : ℕ} (hd : Module.finrank ℚ_[2] K = n)
    {G : Type} [AddCommGroup G] (e : A.pointsOver K ≃+ G) :
    ∃ g : (Fin n → ℤ_[2]) →+ G, Function.Injective g ∧ g.range.index ≠ 0 := by
  letI : CompactSpace (A.pointsOver K) := proper_fieldPoints_compact A.variety K
  letI : IsTopologicalAddGroup (A.pointsOver K) := Q484.Rank.ambientAbelian K A
  obtain ⟨exp,log,he,he0,hl,hl0,left,right,add⟩ := groupFlow 2 A C ultra good
  obtain ⟨f,hf,index⟩ := openFlowLattice hd exp log he he0 hl hl0 left right add
  exact transferIndex e f hf index

end Q484.Curve
