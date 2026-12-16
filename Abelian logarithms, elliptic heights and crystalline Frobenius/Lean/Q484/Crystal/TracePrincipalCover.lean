import Mathlib

namespace Q484.Crystal
open PrimeSpectrum TopologicalSpace
variable {R k : Type*} [CommRing R] [Field k]

theorem trace_principal_cover (P : PrimeSpectrum R) (U : Opens (PrimeSpectrum R))
    (h : P ∈ U) : ∃ d : R, P ∈ basicOpen d ∧ basicOpen d ≤ U := by
  obtain ⟨_,⟨d,rfl⟩,hd,hle⟩ := isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen P h
  exact ⟨d,hd,hle⟩

theorem trace_principal_cover_point (P : PrimeSpectrum R) (U : Opens (PrimeSpectrum R))
    (h : P ∈ U) (f : R →+* k) (hf : P.asIdeal = RingHom.ker f) :
    ∃ d : R, P ∈ basicOpen d ∧ basicOpen d ≤ U ∧ f d ≠ 0 ∧
      ∃ g : Localization.Away d →+* k,
        ∀ r : R, g (algebraMap R (Localization.Away d) r) = f r := by
  obtain ⟨d,hd,hle⟩ := trace_principal_cover P U h
  have hn : f d ≠ 0 := by
    have he := (mem_basicOpen d P).mp hd
    rw [hf,RingHom.mem_ker] at he
    exact he
  have hu : IsUnit (f d) := isUnit_iff_ne_zero.mpr hn
  exact ⟨d,hd,hle,hn,IsLocalization.Away.lift d hu,fun r =>
    IsLocalization.Away.lift_eq d hu r⟩

theorem trace_principal_cover_kernel (f : R →+* k) (U : Opens (PrimeSpectrum R))
    (h : (⟨RingHom.ker f, RingHom.ker_isPrime f⟩ : PrimeSpectrum R) ∈ U) :
    ∃ d : R, basicOpen d ≤ U ∧ f d ≠ 0 ∧
      ∃ g : Localization.Away d →+* k,
        ∀ r : R, g (algebraMap R (Localization.Away d) r) = f r := by
  obtain ⟨d,_,hle,hn,hg⟩ := trace_principal_cover_point _ U h f rfl
  exact ⟨d,hle,hn,hg⟩

end Q484.Crystal

