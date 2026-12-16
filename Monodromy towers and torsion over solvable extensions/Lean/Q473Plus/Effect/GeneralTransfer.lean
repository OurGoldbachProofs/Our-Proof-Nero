import Q473Plus.Effect.MIT04

namespace Q473Plus.Effect.Atlas
open UniformBombieriLang.BirationalTypes
variable {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

noncomputable def transfer_derivation (e : K ≃ₐ[k] L) (D : Derivation k K K) :
    Derivation k L L where
  toLinearMap := e.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz,smul_eq_mul]

theorem transfer_derivation_apply (e : K ≃ₐ[k] L) (D : Derivation k K K) (x : K) :
    transfer_derivation e D (e x) = e (D x) := by
  change e (D (e.symm (e x))) = _
  rw [e.symm_apply_apply]

noncomputable def restrict_valuation (e : K ≃ₐ[k] L) (O : ValuationSubring L) :
    O.comap e.toRingEquiv.toRingHom ≃+* O where
  toFun x := ⟨e x.val,x.property⟩
  invFun y := ⟨e.symm y.val, by
    change e (e.symm y.val) ∈ O
    rw [e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  map_add' x y := Subtype.ext (map_add e _ _)

theorem transfer_regular (e : K ≃ₐ[k] L) {n m : ℕ} {D : Fin n → Derivation k K K}
    {g : K} (h : Regular D m g) :
    Regular (fun i => transfer_derivation e (D i)) m (e g) := by
  intro O hO hc
  let S := O.comap e.toRingEquiv.toRingHom
  have dvr : IsDiscreteValuationRing S :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (restrict_valuation e O).symm
  have hS (c : k) : algebraMap k K c ∈ S := by
    change e (algebraMap k K c) ∈ O
    rw [e.commutes]
    exact hc c
  obtain ⟨a,u,eq⟩ := h S dvr hS
  refine ⟨restrict_valuation e O a,fun i => restrict_valuation e O (u i),?_⟩
  change e g = e a.val *
    (Matrix.of fun i j => transfer_derivation e (D i) (e (u j).val)).det ^ m
  rw [eq,map_mul,map_pow]
  simp only [transfer_derivation_apply]
  congr 2
  exact e.toRingEquiv.toRingHom.map_det _

end Q473Plus.Effect.Atlas

