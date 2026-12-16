import Q484.Spectral.LatticeFrontier
import Q484.Spectral.SweepEvaluate

namespace Q484.Spectral
noncomputable section

variable {r R n : ℕ} {A : Type} {P : A → FixedPorts r R}
    {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
    (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)

abbrev latticeInternalWords :=
  internalWords (latticeStop c seq) (fun e => ZMod (P e.1).m) n

include ord in
theorem latticeStart_le_end (e : LatticeEdge P) : latticeStart c seq e ≤ n :=
  Nat.le_of_lt_succ ((latticeStart_lt_stop c seq e ord).trans_le (latticeStop_le c seq e))

def latticeInternalEquiv :
    latticeInternalWords c seq × latticeFrontierWords c seq n ≃
      ((e : LatticeEdge P) → ZMod (P e.1).m) where
  toFun p e := sweepRead (latticeStart c seq) (latticeStop c seq) (fun e => ZMod (P e.1).m)
    n p.2 p.1 e (latticeStart_le_end c seq ord e)
  invFun f := (fun e => f e.val, fun e => f e.val)
  left_inv p := by
    apply Prod.ext
    · funext e
      simp only [sweepRead, dite_eq_left e.property]
    · funext e
      simp only [sweepRead, dite_eq_right (not_le_of_gt e.property.2)]
  right_inv f := by
    funext e
    by_cases he : latticeStop c seq e ≤ n <;> simp [sweepRead, he]

include ord in
theorem latticeInternalEquiv_apply (z : latticeInternalWords c seq)
    (x : latticeFrontierWords c seq n) (e : LatticeEdge P) (he : latticeStart c seq e ≤ n) :
    latticeInternalEquiv c seq ord (z,x) e =
      sweepRead (latticeStart c seq) (latticeStop c seq) (fun e => ZMod (P e.1).m)
        n x z e he := rfl

include ord in
theorem latticeInternalEquiv_last (z : latticeInternalWords c seq)
    (x : latticeFrontierWords c seq n) (e : latticeCut c seq n) :
    latticeInternalEquiv c seq ord (z,x) e.val = x e := by
  rw [latticeInternalEquiv_apply c seq ord z x _ e.property.1]
  exact dite_eq_right (not_le_of_gt e.property.2)

include ord in
theorem latticeInternalEquiv_inner (z : latticeInternalWords c seq)
    (x : latticeFrontierWords c seq n) (e : LatticeEdge P) (he : latticeStop c seq e ≤ n) :
    latticeInternalEquiv c seq ord (z,x) e = z ⟨e,he⟩ := by
  rw [latticeInternalEquiv_apply c seq ord z x _ (latticeStart_le_end c seq ord e)]
  exact dite_eq_left he

end
end Q484.Spectral
