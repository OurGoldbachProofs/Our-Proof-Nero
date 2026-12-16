import Q484.CrystalFull.TransportBoundary

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

theorem transport_overlap_derivation (M : Submonoid B) [IsLocalization M T]
    (ω : Ω[B⁄R]) (v : Ω[C⁄R])
    (d : Derivation R B B) (hd : d.liftKaehlerDifferential ω = 1)
    (left : Function.Surjective fun a : B => a • ω)
    (right : Function.Surjective fun a : C => a • v)
    (glue : KaehlerDifferential.map R R B T ω = KaehlerDifferential.map R R C T v) :
    ∃ δ : Derivation R T T,
      (∀ t, δ t • KaehlerDifferential.map R R B T ω = D R T t) ∧
      (∀ b : B, ∃ x : B, δ (algebraMap B T b) = algebraMap B T x) ∧
      (∀ c : C, ∃ y : C, δ (algebraMap C T c) = algebraMap C T y) := by
  let w := KaehlerDifferential.map R R B T ω
  have inj := trace_basis_overlap T M d ω hd
  have sur : Function.Surjective (fun x : T => x • w) := by
    intro z
    obtain ⟨⟨m,s⟩,hs⟩ := IsLocalizedModule.surj M (KaehlerDifferential.map R R B T) z
    obtain ⟨b,rfl⟩ := left m
    change s.val • z = KaehlerDifferential.map R R B T (b • ω) at hs
    rw [map_smul,← algebraMap_smul T s.val,← algebraMap_smul T b] at hs
    obtain ⟨a,ha⟩ := IsLocalization.map_units T s
    refine ⟨↑a⁻¹ * algebraMap B T b,?_⟩
    change (↑a⁻¹ * algebraMap B T b) • w = z
    change algebraMap B T s.val • z = algebraMap B T b • w at hs
    change ↑a = algebraMap B T s.val at ha
    rw [mul_smul,← hs,← ha,← mul_smul,Units.inv_mul,one_smul]
  let e := LinearEquiv.ofBijective (LinearMap.toSpanSingleton T (Ω[T⁄R]) w) ⟨inj,sur⟩
  let δ : Derivation R T T := e.symm.toLinearMap.compDer (D R T)
  have he (x : T) : δ x • w = D R T x := e.apply_symm_apply _
  refine ⟨δ,he,?_,?_⟩
  · intro b
    obtain ⟨x,hx⟩ := left (D R B b)
    refine ⟨x,inj ?_⟩
    change δ (algebraMap B T b) • w = algebraMap B T x • w
    have h := congrArg (KaehlerDifferential.map R R B T) hx
    rw [map_smul,KaehlerDifferential.map_D] at h
    rw [he,algebraMap_smul]
    exact h.symm
  · intro c
    obtain ⟨x,hx⟩ := right (D R C c)
    refine ⟨x,inj ?_⟩
    change δ (algebraMap C T c) • w = algebraMap C T x • w
    rw [he]
    unfold w
    have h := congrArg (KaehlerDifferential.map R R C T) hx
    rw [map_smul,KaehlerDifferential.map_D] at h
    rw [glue,algebraMap_smul]
    exact h.symm

end Q484.Crystal



