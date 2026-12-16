import Q484.Curve.ArithmeticTrace
import Q484.Curve.PointTrace
import Q484.Curve.LocalOrbit

namespace Q484.Curve
noncomputable section

variable {F : Type*} [Field F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [IsGalois ℚ_[2] F] (hd : Module.finrank ℚ_[2] F = 5)

def localTraceEnumeration : Fin 5 ≃ (F ≃ₐ[ℚ_[2]] F) :=
  Equiv.ofBijective _ (localPowersBijective hd (localFiveGenerator hd).choose_spec)

def localTraceEmbeddings (i : Fin 5) : F →+* F :=
  (localTraceEnumeration hd i).toRingEquiv.toRingHom

theorem localTraceStable (σ : F ≃ₐ[ℚ_[2]] F) :
    ∃ π : Equiv.Perm (Fin 5), ∀ i, σ.toRingEquiv.toRingHom.comp (localTraceEmbeddings hd i)
      = localTraceEmbeddings hd (π i) := by
  let e := localTraceEnumeration hd
  refine ⟨(e.trans (Equiv.mulLeft σ)).trans e.symm, fun i => ?_⟩
  change _ = (e (e.symm (σ * e i))).toRingEquiv.toRingHom
  rw [e.apply_symm_apply]
  rfl

variable [CharZero F] [DecidableEq F] [DecidableEq ℚ_[2]]

def localPointTrace : (descentCurve F).Point →+ (descentCurve ℚ_[2]).Point :=
  pointTrace ℚ_[2] (localTraceEmbeddings hd) (localTraceStable hd)

theorem localPointTrace_degree (x : (descentCurve ℚ_[2]).Point) :
    localPointTrace hd (descentPointMap (algebraMap ℚ_[2] F) x) = 5 • x := by
  apply pointTrace_degree
  intro i
  ext a
  exact (localTraceEnumeration hd i).commutes a

theorem localPointTrace_inv (σ : F ≃ₐ[ℚ_[2]] F) (x : (descentCurve F).Point) :
    localPointTrace hd (descentPointMap σ.toRingEquiv.toRingHom x) = localPointTrace hd x := by
  let e := localTraceEnumeration hd
  refine pointTrace_invariant _ _ _ _ ((e.trans (Equiv.mulRight σ)).trans e.symm) ?_ x
  intro i
  change _ = (e (e.symm (e i * σ))).toRingEquiv.toRingHom
  rw [e.apply_symm_apply]
  rfl

theorem localPointTrace_sum (σ : F ≃ₐ[ℚ_[2]] F) (ho : orderOf σ = 5)
    (y : (descentCurve F).Point) :
    let a := descentPointMap σ.toRingEquiv.toRingHom
    y + a y + a (a y) + a (a (a y)) + a (a (a (a y))) =
      descentPointMap (algebraMap ℚ_[2] F) (localPointTrace hd y) := by
  let p := Equiv.ofBijective _ (localPowersBijective hd ho)
  let e := localTraceEnumeration hd
  have perm := Equiv.sum_comp (p.trans e.symm) (fun i => descentPointMap (localTraceEmbeddings hd i) y)
  have hp (i : Fin 5) : localTraceEmbeddings hd ((p.trans e.symm) i) =
      (σ ^ i.val).toRingEquiv.toRingHom := by
    change (e (e.symm (p i))).toRingEquiv.toRingHom = _
    rw [e.apply_symm_apply]
    rfl
  simp only [hp] at perm
  unfold localPointTrace
  rw [pointTrace_sum, ← perm, Fin.sum_univ_five]
  simp only [add_assoc, descentPointMap_comp]
  cases y <;> rfl

end


noncomputable section
open Module
variable {F : Type} [Field F] [CharZero F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [IsGalois ℚ_[2] F] [DecidableEq DescentField] [DecidableEq F] [DecidableEq ℚ_[2]]

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

/-- Mordell–Weil supplies the global finite generation. On the local
side use topological compactness and the two open logarithm charts. -/
theorem arithmetic_local_trace_rank
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
    [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C]
    (ι : DescentField →+* F) (hd : finrank ℚ_[2] F = 5)
    {O R k : Type*} [CommRing O] [IsDomain O] [IsIntegrallyClosed O]
    [Algebra O F] [IsFractionRing O F] [CommRing R] [Field k] [Fintype k]
    (q : O →+* R) (ρ : R →+* k) (card : Fintype.card k = 32)
    (surj : Function.Surjective q)
    (four : ∀ x, q x = 0 ↔ (4 : O) ∣ x)
    (two : ∀ x, ρ (q x) = 0 ↔ (2 : O) ∣ x)
    (nz : (2 : O) ≠ 0) (t : O) (ht : t^5 = t^3 + 1)
    (e : ι descentTheta = algebraMap O F t)
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (base : B →+ C) (comm : ∀ x, localPointTrace hd (descentPointMap ι x) = base (tr x))
    (res : ∀ x, descentPointMap ι (incl x) = descentPointMap (algebraMap ℚ_[2] F) (base x))
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V) :
    pointKernelRank (X := G) (Y := B) tr = 2 := by
  exact arithmetic_trace_rank ι hd q ρ card surj four two nz t ht e tr incl deg
    (localPointTrace hd) (descentPointMap (algebraMap ℚ_[2] F)) (localPointTrace_degree hd)
    base comm res U hU u V hV v (localPointTrace_inv hd) (localPointTrace_sum hd)

end
end Q484.Curve
