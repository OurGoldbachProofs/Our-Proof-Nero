import Mathlib

namespace Q484.Crystal

variable {L : Type*} [Field L]

noncomputable def traceLaurentMap (K : Subfield L) : LaurentSeries K →+* LaurentSeries L where
  toFun x := HahnSeries.map x K.subtype
  map_zero' := by ext i; simp
  map_one' := by ext i; by_cases h : i = 0 <;> simp [HahnSeries.coeff_one, h]
  map_add' x y := by ext i; simp
  map_mul' x y := HahnSeries.map_mul K.subtype.toNonUnitalRingHom

@[simp] theorem traceLaurentMap_coeff (K : Subfield L) (x : LaurentSeries K) (i : ℤ) :
    (traceLaurentMap K x).coeff i = (x.coeff i : L) := rfl

theorem traceLaurentMap_coeff_mem (K : Subfield L) (x : LaurentSeries K) (i : ℤ) :
    (traceLaurentMap K x).coeff i ∈ K := (x.coeff i).property

theorem traceLaurentMap_mem_iff (K : Subfield L) (x : LaurentSeries L) :
    x ∈ (traceLaurentMap K).range ↔ ∀ i : ℤ, x.coeff i ∈ K := by
  constructor
  · rintro ⟨y, rfl⟩
    exact traceLaurentMap_coeff_mem K y
  · intro h
    let y : LaurentSeries K :=
      { coeff := fun i => ⟨x.coeff i, h i⟩
        isPWO_support' := x.isPWO_support.mono (by
          intro i hi he
          exact hi (Subtype.ext he)) }
    exact ⟨y, by ext i; rfl⟩

theorem traceLaurentMap_C (K : Subfield L) (a : K) :
    traceLaurentMap K (HahnSeries.C a) = HahnSeries.C (a : L) :=
  HahnSeries.map_C a K.subtype

end Q484.Crystal
