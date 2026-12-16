import Mathlib

namespace Q484.Upper

variable (K L : Type) [Field K] [NumberField K] [Field L] [Algebra K L]
  [FiniteDimensional K L]

include K in
theorem towerNumberField : NumberField L := by
  letI : CharZero L := ⟨fun m n h => by
    apply Nat.cast_injective (R := K)
    apply (algebraMap K L).injective
    simpa only [map_natCast] using h⟩
  letI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  constructor <;> infer_instance

theorem towerGalois [Normal K L] : IsGalois K L := by
  constructor <;> infer_instance

end Q484.Upper
