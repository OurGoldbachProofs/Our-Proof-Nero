import Q484.CrystalFull.LiftMove

namespace Q484.CrystalFull
open IsLocalRing

theorem MarkedReduction.of_conjugate_place {K k : Type*} [Field K] [DecidableEq K]
    [IsAlgClosed K] [Infinite K] [Field k]
    {B B' : ValuationSubring K} [DecidableEq (ResidueField B)] [DecidableEq (ResidueField B')]
    {V : WeierstrassCurve k} {T : Bool × Bool → MvPolynomial Bool k}
    (m : MarkedReduction B V T) (σ : K ≃+* K) (same : ∀ x : K, σ x ∈ B' ↔ x ∈ B) :
    Nonempty (MarkedReduction B' V T) := by
  let f : B →+* B' := (σ.toRingHom.comp B.toSubring.subtype).codRestrict B'.toSubring
    (fun x => (same x).mpr x.property)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (σ.injective (congrArg B'.toSubring.subtype h))
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := σ.surjective (y : K)
    have h : x ∈ B := (same x).mp (by rw [hx]; exact y.property)
    exact ⟨⟨x,h⟩,Subtype.ext hx⟩
  let g : B ≃+* B' := RingEquiv.ofBijective f ⟨inj,surj⟩
  refine m.changePlace g σ (ResidueField.mapEquiv g) rfl ?_
  apply RingHom.ext
  intro x
  exact (ResidueField.map_residue (g : B →+* B') x).symm

end Q484.CrystalFull

