import Q473Plus.Volume.RegularCenter

namespace Q473Plus.Volume
open scoped Classical

/-- A local cone on the fixed resolution. The coefficient in the log
frame of K + D∞ contains an mth power of each finite coordinate. -/
structure FixedCone (S : Type) [CommRing S] (t : S) (m : ℕ) (residual : S) where
  r : ℕ
  d : ℕ
  w : Fin r → Fin d → ℕ
  a : Fin d
  nonzero : ∃ i, 0 < w i a
  V : Type
  [vAdd : AddCommGroup V]
  [vMod : Module ℚ V]
  κ : Type
  v : Fin r → V
  forms : κ → V →ₗ[ℚ] ℚ
  sign : ∀ k, (∀ i, 0 ≤ forms k (v i)) ∨ (∀ i, forms k (v i) ≤ 0)
  zero : ∀ k, forms k (∑ i, (w i a : ℚ) • v i) = 0
  G : Type
  [group : Group G]
  T : Fin r → G
  b : ℕ
  hb : 0 < b
  log_zero : ∀ i, (∀ k, forms k (v i) = 0) → T i ^ b = 1
  z : Fin d → S
  parameter : z a = t
  u : Fin r → S
  coefficient : S
  local_frame : residual =
    (∏ i ∈ Finset.univ.filter (fun i => IsOfFinOrder (T i)),
        Cartier.toricCoordinates w z u i ^ m) * coefficient

attribute [instance] FixedCone.vAdd FixedCone.vMod FixedCone.group

theorem FixedCone.regular {S : Type} [CommRing S] {t residual : S} {m : ℕ}
    (C : FixedCone S t m residual) : t ^ m ∣ residual := by
  rw [← C.parameter]
  refine finite_center_regular C.w C.a C.nonzero C.v C.forms C.sign C.zero
    C.T C.b C.hb C.log_zero C.z C.u m residual ?_
  intro i hi
  apply dvd_trans _ C.local_frame.symm.dvd
  apply dvd_mul_of_dvd_left
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

end Q473Plus.Volume
