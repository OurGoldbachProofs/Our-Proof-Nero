import Q484.Crystal.KahlerDeRham

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

structure TraceCechBasis (R B C T : Type u) [CommRing R] [CommRing B] [CommRing C] [CommRing T]
    [Algebra R B] [Algebra R C] [Algebra R T]
    [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T] where
  ω : LinearMap.ker (kahlerTotalNext R B C T)
  η : LinearMap.ker (kahlerTotalNext R B C T)
  regular : ω.val.2 = 0
  decompose : ∀ t : T, ∃ (s : R) (u : B × C), t = s • η.val.2 + (kahlerTotalD R B C T u).2
  detect : ∀ (s : R) (u : B × C), s • η.val.2 = (kahlerTotalD R B C T u).2 → s = 0
  constants : ∀ u : B × C, (kahlerTotalD R B C T u).2 = 0 → kahlerTotalD R B C T u = 0
  glue : ∀ z : LinearMap.ker (kahlerTotalNext R B C T), z.val.2 = 0 → ∃ r : R, z = r • ω
  faithful : ∀ r : R, r • ω = 0 → r = 0

namespace TraceCechBasis
variable (P : TraceCechBasis R B C T)

noncomputable def vector : R × R →ₗ[R] LinearMap.ker (kahlerTotalNext R B C T) where
  toFun p := p.1 • P.ω + p.2 • P.η
  map_add' p q := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_smul' c p := by simp only [Prod.smul_fst,Prod.smul_snd,smul_add,smul_assoc,RingHom.id_apply]

theorem vector_detect (p : R × R) (u : B × C)
    (hu : (P.vector p).val = kahlerTotalD R B C T u) : p = 0 := by
  have h := congrArg Prod.snd hu
  change p.1 • P.ω.val.2 + p.2 • P.η.val.2 = _ at h
  rw [P.regular,smul_zero,zero_add] at h
  have hs := P.detect p.2 u h
  rw [hs,zero_smul] at h
  rw [P.constants u h.symm] at hu
  have hv : p.1 • P.ω + p.2 • P.η = 0 := Subtype.ext hu
  rw [hs,zero_smul,add_zero] at hv
  exact Prod.ext (P.faithful _ hv) hs

theorem vector_span (z : LinearMap.ker (kahlerTotalNext R B C T)) :
    ∃ (p : R × R) (u : B × C), z.val - (P.vector p).val = kahlerTotalD R B C T u := by
  obtain ⟨s,u,hu⟩ := P.decompose z.val.2
  let v : LinearMap.ker (kahlerTotalNext R B C T) :=
    ⟨kahlerTotalD R B C T u,kahlerTotalSquare R B C T u⟩
  have h : (z - s • P.η - v).val.2 = 0 := by
    change z.val.2 - s • P.η.val.2 - (kahlerTotalD R B C T u).2 = 0
    rw [hu]; abel
  obtain ⟨r,hr⟩ := P.glue _ h
  refine ⟨(r,s),u,?_⟩
  have e : z - P.vector (r,s) = v := by
    change z - (r • P.ω + s • P.η) = v
    rw [← hr]; abel
  exact congrArg Subtype.val e

noncomputable def equiv : (R × R) ≃ₗ[R] (curveCech R B C T).homology := by
  let D₀ := cechBoundaries (kahlerTotalD R B C T) _ (kahlerTotalSquare R B C T)
  let f := D₀.mkQ.comp P.vector
  refine (LinearEquiv.ofBijective f ⟨?_,?_⟩).trans (curveCechForms R B C T).symm
  · intro p q h
    have hz : f (p-q) = 0 := by rw [map_sub,h,sub_self]
    have mem : P.vector (p-q) ∈ D₀ := (Submodule.Quotient.mk_eq_zero D₀).mp hz
    obtain ⟨u,hu⟩ := mem
    exact sub_eq_zero.mp (P.vector_detect _ u (congrArg Subtype.val hu.symm))
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨p,u,hu⟩ := P.vector_span z
      refine ⟨p,?_⟩
      symm
      change Submodule.Quotient.mk (p := D₀) z = Submodule.Quotient.mk (P.vector p)
      rw [Submodule.Quotient.eq]
      exact ⟨u,Subtype.ext hu.symm⟩

end TraceCechBasis
end Q484.Crystal

