import Q473Plus.Volume.FixedCone
import Q473Plus.Volume.NormalBig

namespace Q473Plus.Volume

open scoped Classical

/-- Divisorial local data on the fixed normal cover. The local equation
is only prescribed up to a unit. -/
structure LocalCorrection (R : Type) [CommRing R] (m : ℕ) (y s : R) where
  G : Type
  H : Type
  [gg : Group G]
  [hh : Group H]
  reduction : G →* H
  torsionFree : ∀ g : G, reduction g = 1 → IsOfFinOrder g → g = 1
  T : G
  short : Prop
  sheet : H
  t : R
  divisible : short → IsOfFinOrder T → orderOf T ∣ m
  equation : Associated y (if short ∧ IsOfFinOrder T then
    (t ^ Function.minimalPeriod (Equiv.mulLeft (reduction T)) sheet) ^ (m / orderOf T)
    else 1)
  cone : short → IsOfFinOrder T → FixedCone R t m s

attribute [instance] LocalCorrection.gg LocalCorrection.hh

theorem LocalCorrection.dvd {R : Type} [CommRing R] {m : ℕ} {y s : R}
    (C : LocalCorrection R m y s) : y ∣ s := by
  apply dvd_trans C.equation.dvd
  split
  · rename_i h
    obtain ⟨u, hu⟩ := (C.cone h.1 h.2).regular
    exact (finite_normal_correction_dvd C.reduction C.torsionFree C.T h.2 C.sheet
      m (C.divisible h.1 h.2) C.t u).trans hu.symm.dvd
  · exact one_dvd _

end Q473Plus.Volume
