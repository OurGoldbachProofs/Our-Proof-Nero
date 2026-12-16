import Q484.Curve.StollStandardArc

namespace Q484.Curve
open Polynomial Filter Topology
noncomputable section
set_option maxHeartbeats 1000000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {S : Type} [CommRing S] [Algebra k[X] S]
    {L : Type} [NontriviallyNormedField L] [Algebra k L]

theorem stollEtaleArc {R : Type} [CommRing R] [Algebra k R]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra k L]
    (x : R →ₐ[k] k) (t : R) (ht : x t = 0)
    (het : letI := (Polynomial.aeval t : k[X] →ₐ[k] R).toRingHom.toAlgebra
           Algebra.FinitePresentation k[X] R ∧
           ∃ r, x r ≠ 0 ∧ Algebra.Etale k[X] (Localization.Away r)) :
    ∃ y : L → R →ₐ[k] L, (∀ a, y 0 a = algebraMap k L (x a)) ∧
      (∀ a, AnalyticAt L (fun z => y z a) 0) ∧ (fun z => y z t) =ᶠ[𝓝 0] id := by
  classical
  letI := (Polynomial.aeval t : k[X] →ₐ[k] R).toRingHom.toAlgebra
  obtain ⟨hfp,r,hr,het'⟩ := het
  let m : PrimeSpectrum R := ⟨RingHom.ker x.toRingHom, RingHom.ker_isPrime x.toRingHom⟩
  haveI : m.asIdeal.IsPrime := RingHom.ker_isPrime x.toRingHom
  have hm : m ∈ PrimeSpectrum.basicOpen r := hr
  have hi : Algebra.IsEtaleAt k[X] m.asIdeal :=
    (Algebra.basicOpen_subset_etaleLocus_iff_etale (R := k[X]) (f := r)).mpr het' hm
  obtain ⟨s,hs,hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := k[X]) m.asIdeal
  let B := Localization.Away s
  let e : R →ₐ[k] L := (Algebra.ofId k L).comp x
  have hu : IsUnit (e.toRingHom s) := isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (algebraMap k L).injective).mpr (show x s ≠ 0 from hs))
  let q : B →+* L := IsLocalization.Away.lift s hu
  have hq (a : R) : q (algebraMap R B a) = e a := IsLocalization.Away.lift_eq s hu a
  have he (a : k[X]) : q (algebraMap k[X] B a) = stollBaseEval k (0:L) a := by
    rw [IsScalarTower.algebraMap_apply k[X] R B,hq]
    change e (aeval t a) = aeval (0:L) a
    rw [← aeval_algHom_apply,show e t = 0 from (congrArg (algebraMap k L) ht).trans (map_zero _)]
  let P : StandardEtalePresentation k[X] B := Classical.choice inferInstance
  obtain ⟨y,hy,ay,hcomm⟩ := stollStandardArc P q he
  have hc : ∀ᶠ z in 𝓝 (0:L), ∀ a : k[X],
      y z (algebraMap R B (aeval t a)) = stollBaseEval k z a := by
    filter_upwards [hcomm] with z hz
    intro a
    have h := hz a
    rw [IsScalarTower.algebraMap_apply k[X] R B] at h
    exact h
  let w : L → R →ₐ[k] L := fun z =>
    if h : ∀ a : k[X], y z (algebraMap R B (aeval t a)) = stollBaseEval k z a then
      { (y z).comp (algebraMap R B) with
        commutes' := by
          intro c
          have h' := h (C c)
          rw [aeval_C] at h'
          refine h'.trans ?_
          change aeval z (C c) = algebraMap k L c
          rw [aeval_C] }
    else e
  have hw (a : R) : (fun z => w z a) =ᶠ[𝓝 0] fun z => y z (algebraMap R B a) := by
    filter_upwards [hc] with z hz
    dsimp only [w]
    rw [dif_pos hz]
    rfl
  refine ⟨w,fun a => (hw a).self_of_nhds.trans ((hy _).trans (hq a)),
    fun a => (ay _).congr (hw a).symm,?_⟩
  filter_upwards [hw t,hc] with z hz ha
  have h := ha X
  rw [aeval_X] at h
  refine hz.trans (h.trans ?_)
  change aeval z (X : k[X]) = z
  rw [aeval_X]

end
end Q484.Curve




