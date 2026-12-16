import Q484.Curve.LocalOrbit
import Q484.Curve.FreeLattice
import Q484.Curve.KernelRank
import Q484.Curve.ConcreteRank

namespace Q484.Curve
open Module
noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℚ_[2] F] [FiniteDimensional ℚ_[2] F]
  [IsGalois ℚ_[2] F] [DecidableEq DescentField] [DecidableEq F] [DecidableEq ℚ_[2]]

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve F)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

def pointKernelRank {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) :=
  finrank ℤ f.ker

/-- Mordell–Weil supplies the global finite generation. On the local
side use topological compactness and the two open logarithm charts. -/
theorem arithmetic_trace_rank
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
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (base : B →+ C) (comm : ∀ x, lt (descentPointMap ι x) = base (tr x))
    (res : ∀ x, descentPointMap ι (incl x) = li (base x))
    (U : AddSubgroup L) (hU : IsOpen (U : Set L)) (u : (Fin 5 → ℤ_[2]) ≃+ U)
    (V : AddSubgroup C) (hV : IsOpen (V : Set C)) (v : (Fin 1 → ℤ_[2]) ≃+ V)
    (inv : ∀ σ : F ≃ₐ[ℚ_[2]] F, ∀ x, lt (descentPointMap σ.toRingEquiv.toRingHom x) = lt x)
    (sum : ∀ σ : F ≃ₐ[ℚ_[2]] F, orderOf σ = 5 → ∀ y,
      let a := descentPointMap σ.toRingEquiv.toRingHom
      y + a y + a (a y) + a (a (a y)) + a (a (a (a y))) = li (lt y)) :
    pointKernelRank (X := G) (Y := B) tr = 2 := by
  obtain ⟨r,g,ig,fg⟩ := free_lattice G
  obtain ⟨s,b,ib,fb⟩ := free_lattice B
  obtain ⟨l,il,fl⟩ := open_lattice U hU u
  obtain ⟨c,ic,fc⟩ := open_lattice V hV v
  have root : (ι descentTheta)^5 = (ι descentTheta)^3 + 1 := by
    simpa using congrArg ι descentThetaRelation
  obtain ⟨σ,ho,dist,_⟩ := localTwoFiveRoots hd root
  have pow (n : ℕ) (a : F) : σ.toRingEquiv.toRingHom^[n] a = (σ ^ n) a := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      rfl
  have distinct : Function.Injective
      (fun j : Fin 5 => σ.toRingEquiv.toRingHom^[j.val] (ι descentTheta)) := by
    simpa only [pow] using dist
  unfold pointKernelRank
  apply traceKernelRank («G» := G) («B» := B) tr incl deg g ig fg b ib fb
  exact concreteRankFromSupport ι σ.toRingEquiv.toRingHom distinct hd q ρ card surj
    four two nz t ht e tr incl deg lt li ldeg base comm res g ig fg b ib fb
    l il fl c ic fc (inv σ) (sum σ ho)

end
end Q484.Curve




