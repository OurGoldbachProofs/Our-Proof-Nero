import Mathlib

namespace Q484.Curve

open Module Function

variable {k D G N L U : Type*} [Field k]
  [AddCommGroup D] [Module k D] [FiniteDimensional k D]
  [AddCommGroup G] [Module k G] [FiniteDimensional k G]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N]
  [AddCommGroup L] [Module k L]
  [AddCommGroup U] [Module k U]

/-- Lines 4543–45. Two independent local images exhaust the available
global norm kernel. The source parametrizes the two unit classes. -/
theorem normKernel_localization (units : D →ₗ[k] N) (loc : N →ₗ[k] U)
    (hd : finrank k D = 2) (hn : finrank k N ≤ 2)
    (hind : Injective (loc.comp units)) :
    finrank k N = 2 ∧ Surjective units ∧ Injective loc := by
  have hi : Injective units := by
    intro x y h
    apply hind
    exact congrArg loc h
  have he : finrank k D = finrank k N :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hn.trans hd.ge)
  have hs : Surjective units :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  refine ⟨he.symm.trans hd, hs, ?_⟩
  intro x y h
  obtain ⟨a, rfl⟩ := hs x
  obtain ⟨b, rfl⟩ := hs y
  have hab : a = b := hind h
  exact congrArg units hab

/-- Lines 4560–68, applied over F₂. G and L are the global and local
trace kernels. The two points in G are obtained by subtracting the
rational splitting of their traces. Their first local coordinates
are unchanged because their local traces vanish. The nonzero-map
criterion is supplied by irreducibility and equivariance. -/
theorem traceKernel_dimension
    (points : D →ₗ[k] G) (first second : G →ₗ[k] N)
    (atTwo : G →ₗ[k] L) (loc : N →ₗ[k] U)
    (fstLocal sndLocal : L →ₗ[k] U)
    (hd : finrank k D = 2) (hn : finrank k N ≤ 2)
    (hind : Injective (loc.comp (first.comp points)))
    (hpair : Injective (first.prod second))
    (hf : ∀ x, fstLocal (atTwo x) = loc (first x))
    (hs : ∀ x, sndLocal (atTwo x) = loc (second x))
    (hirr : fstLocal ≠ 0 → Injective fstLocal) :
    finrank k G = 2 := by
  obtain ⟨dimN, _, injLoc⟩ :=
    normKernel_localization (first.comp points) loc hd hn hind
  have injPoints : Injective points := by
    intro x y h
    apply hind
    exact congrArg (fun z => loc (first z)) h
  have injFst : Injective fstLocal := by
    apply hirr
    intro hz
    haveI : Nontrivial D := Module.finrank_pos_iff.mp (by omega : 0 < finrank k D)
    obtain ⟨a, b, hab⟩ := exists_pair_ne D
    apply hab
    apply hind
    change loc (first (points a)) = loc (first (points b))
    simp only [← hf, hz, LinearMap.zero_apply]
  have injFirst : Injective first := by
    intro x y h
    have hl : atTwo x = atTwo y := injFst (by rw [hf, hf, h])
    apply hpair
    apply Prod.ext
    · exact h
    · change second x = second y
      apply injLoc
      rw [← hs, ← hs, hl]
  exact le_antisymm
    ((LinearMap.finrank_le_finrank_of_injective injFirst).trans dimN.le)
    (hd.ge.trans (LinearMap.finrank_le_finrank_of_injective injPoints))

/-- Lines 4524–32. Apply to the norm on global square classes supported
at two. Two independent rational norm values give the lower bound on
the dimension of its range. -/
theorem normKernel_bound (norm : G →ₗ[k] U)
    (htotal : finrank k G ≤ 4) (hr : 2 ≤ finrank k (LinearMap.range norm)) :
    finrank k (LinearMap.ker norm) ≤ 2 := by
  have h := norm.finrank_range_add_finrank_ker
  omega

/-- Line 4560. Project off the rational summand. Compatibility of
restriction with localization ensures that local representatives of
the two points do not change when their local traces are zero. -/
theorem project_trace_points (tr : G →ₗ[k] N) (incl : N →ₗ[k] G)
    (loc : G →ₗ[k] L) (locBase : N →ₗ[k] U) (inclLocal : U →ₗ[k] L)
    (pts : D →ₗ[k] G) (splitTr : ∀ x, tr (incl x) = x)
    (compat : ∀ x, loc (incl x) = inclLocal (locBase x))
    (vanish : ∀ x, locBase (tr (pts x)) = 0) :
    ∃ projected : D →ₗ[k] LinearMap.ker tr,
      ∀ x, loc (projected x) = loc (pts x) := by
  refine ⟨(pts - incl.comp (tr.comp pts)).codRestrict (LinearMap.ker tr) ?_, ?_⟩
  · intro x
    rw [LinearMap.mem_ker]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, splitTr, sub_self]
  · intro x
    change loc (pts x - incl (tr (pts x))) = loc (pts x)
    rw [map_sub, compat, vanish, map_zero, sub_zero]

end Q484.Curve
