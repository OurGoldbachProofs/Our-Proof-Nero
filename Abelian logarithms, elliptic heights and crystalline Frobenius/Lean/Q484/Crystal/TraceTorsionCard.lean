import Q484.Crystal.TraceKernelFaithful
import Q484.Crystal.TracePointMap

namespace Q484.Crystal
open WeierstrassCurve

variable {L : Type*} [Field L] [DecidableEq L]

theorem trace_torsion_card (K : Subfield L) [DecidableEq K] (T : WeierstrassCurve K)
    (d : ℕ) (hd : 0 < d)
    (hK : Nat.card {P : T.toAffine.Point // d • P = 0} = d^2)
    (hL : Nat.card {Q : (T.map K.subtype).toAffine.Point // d • Q = 0} = d^2) :
    ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q := by
  let : Finite {Q : (T.map K.subtype).toAffine.Point // d • Q = 0} :=
    Nat.finite_of_card_ne_zero (hL.trans_ne (pow_ne_zero 2 hd.ne'))
  let i : {P : T.toAffine.Point // d • P = 0} →
      {Q : (T.map K.subtype).toAffine.Point // d • Q = 0} := fun P =>
    ⟨traceKernelPoint T L P.val, by
      change d • traceKernelPoint T L P.val = 0
      rw [← traceKernelPointHom_apply, ← map_nsmul, P.property, map_zero]⟩
  have inj : Function.Injective i := by
    intro x y h
    have e := congrArg (fun t : {Q : (T.map K.subtype).toAffine.Point // d • Q = 0} =>
      t.val) h
    exact Subtype.ext (trace_kernel_point_injective T L e)
  have surj := ((Nat.bijective_iff_injective_and_card i).mpr
    ⟨inj,hK.trans hL.symm⟩).2
  intro Q hQ
  obtain ⟨P,e⟩ := surj ⟨Q,hQ⟩
  exact ⟨P.val,congrArg Subtype.val e⟩

theorem trace_torsion_of_card (K : Subfield L) [DecidableEq K] (p : ℕ)
    (hK : ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      Nat.card {P : T.toAffine.Point // d • P = 0} = d^2)
    (hL : ∀ (E : WeierstrassCurve L) [E.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      Nat.card {Q : E.toAffine.Point // d • Q = 0} = d^2) :
    ∀ (T : WeierstrassCurve K) [T.IsElliptic], ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
        ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q := by
  intro T _ d hd hp
  exact trace_torsion_card K T d hd (hK T d hd hp) (hL _ d hd hp)

end Q484.Crystal
