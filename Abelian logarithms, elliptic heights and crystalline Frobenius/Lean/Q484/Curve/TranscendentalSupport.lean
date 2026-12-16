import Q484.Curve.AffineGerm

namespace Q484.Curve
open Polynomial Cardinal
variable {F R L : Type} [Field F] [CommRing R] [IsDomain R] [Field L]
  [Algebra F R] [Algebra F L]

/-- A single transcendental regular value forces generic support on
an integral affine curve. -/
theorem affine_transcendental_injective (g : R →ₐ[F] L)
    (hr : Algebra.trdeg F R ≤ 1) (s : R) (hs : Transcendental F (g s)) :
    Function.Injective g := by
  let S := (aeval s : F[X] →ₐ[F] R).range
  have hcomp : g.comp (aeval s) = aeval (g s) := by ext; simp
  have hi : Function.Injective (g.comp S.val) := by
    rintro ⟨x, p, rfl⟩ ⟨y, q, rfl⟩ he
    have he' : (g.comp (aeval s)) p = (g.comp (aeval s)) q := he
    rw [hcomp] at he'
    obtain rfl := transcendental_iff_injective.mp hs he'
    rfl
  have hpos : Algebra.trdeg F S ≠ 0 := by
    intro h
    let _ : Algebra.IsAlgebraic F S := trdeg_eq_zero_iff.mp h
    let u : S := ⟨s, X, aeval_X s⟩
    exact hs ((Algebra.IsAlgebraic.isAlgebraic u).algHom (g.comp S.val))
  have hz : Algebra.trdeg S R = 0 := by
    by_contra h
    rw [← trdeg_add_eq F S (A := R)] at hr
    have htwo : (1 : Cardinal.{0}) + 1 ≤ 1 :=
      (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hpos)
        (Cardinal.one_le_iff_ne_zero.mpr h)).trans hr
    norm_num at htwo
  let _ : Algebra.IsAlgebraic S R := trdeg_eq_zero_iff.mp hz
  apply (injective_iff_map_eq_zero g).mpr
  intro a ha
  by_contra hn
  obtain ⟨b,hb,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := S) a).exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero hn)
  apply hb
  apply hi
  rw [map_zero]
  have h := map_dvd g hd
  rw [ha] at h
  exact zero_dvd_iff.mp h

theorem affine_transcendental_embedding (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [Algebra F K] [IsScalarTower F R K]
    (g : R →ₐ[F] L) (hk : Algebra.trdeg F K ≤ 1) (s : R)
    (hs : Transcendental F (g s)) :
    ∃ e : K →ₐ[F] L, ∀ a, g a = e (algebraMap R K a) := by
  have hr := (trdeg_le_of_injective (IsScalarTower.toAlgHom F R K)
    (IsFractionRing.injective R K)).trans hk
  have hi := affine_transcendental_injective g hr s hs
  refine ⟨IsFractionRing.liftAlgHom (g := g) hi, fun a => ?_⟩
  exact (IsFractionRing.lift_algebraMap (K := K) (g := g.toRingHom) hi a).symm

end Q484.Curve
