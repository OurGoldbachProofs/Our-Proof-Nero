import Q484.Curve.AffineSecant

namespace Q484.Curve
open Polynomial Filter Topology Cardinal
variable {F R L : Type} [Field F] [CommRing R] [IsDomain R] [CharZero R]
  [NontriviallyNormedField L] [Algebra F R] [Algebra F L]

theorem affine_pair_unique [Algebra.FiniteType F R]
    {T : Type*} {l : Filter T} (x y : T → R →ₐ[F] L) (e : R →ₐ[F] L)
    (hx : ∀ b, Tendsto (fun z => x z b) l (𝓝 (e b)))
    (hy : ∀ b, Tendsto (fun z => y z b) l (𝓝 (e b)))
    (hr : Algebra.trdeg F R ≤ 1) (s : R) (hs : Transcendental F (e s)) :
    ∀ᶠ z in l, x z s = y z s → x z = y z := by
  classical
  let S := (aeval s : F[X] →ₐ[F] R).range
  have hpos : Algebra.trdeg F S ≠ 0 := by
    intro h
    let _ : Algebra.IsAlgebraic F S := trdeg_eq_zero_iff.mp h
    let u : S := ⟨s, X, aeval_X s⟩
    exact hs ((Algebra.IsAlgebraic.isAlgebraic u).algHom (e.comp S.val))
  have hz : Algebra.trdeg S R = 0 := by
    by_contra h
    rw [← trdeg_add_eq F S (A := R)] at hr
    have htwo : (1 : Cardinal.{0}) + 1 ≤ 1 :=
      (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hpos)
        (Cardinal.one_le_iff_ne_zero.mpr h)).trans hr
    norm_num at htwo
  let _ : Algebra.IsAlgebraic S R := trdeg_eq_zero_iff.mp hz
  have hi := affine_transcendental_injective e hr s hs
  have hval (a : R) : ∀ᶠ z in l, x z s = y z s → x z a = y z a := by
    obtain ⟨P,hP,hne⟩ := simple_affine_relation S a (Algebra.IsAlgebraic.isAlgebraic a)
    obtain ⟨q,hq,h⟩ := affine_secant S a x y e hx hy P
    filter_upwards [hq.eventually (eventually_ne_nhds ((map_ne_zero_iff _ hi).mpr hne))]
      with z hqz
    intro hxy
    have heq : (x z).comp (aeval s : F[X] →ₐ[F] R) = (y z).comp (aeval s) := by
      ext
      simp [hxy]
    have hb : ∀ b : S, x z b = y z b := by
      rintro ⟨b,p,rfl⟩
      exact DFunLike.congr_fun heq p
    have hz := h z hb
    rw [hP,map_zero,map_zero,sub_zero] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_right hqz)
  obtain ⟨u,hu⟩ := (inferInstance : Algebra.FiniteType F R).1
  filter_upwards [eventually_all.mpr (fun a : ↥u => hval a.val)] with z hz
  intro h
  apply AlgHom.ext
  intro a
  have hm : a ∈ Algebra.adjoin F (u : Set R) := by rw [hu]; trivial
  induction hm using Algebra.adjoin_induction with
  | mem a ha => exact hz ⟨a,ha⟩ h
  | algebraMap a => simp
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mul a b _ _ ha hb => rw [map_mul,map_mul,ha,hb]

end Q484.Curve
