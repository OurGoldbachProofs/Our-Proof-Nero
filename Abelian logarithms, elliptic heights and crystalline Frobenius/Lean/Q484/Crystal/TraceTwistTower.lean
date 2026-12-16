import Q484.Crystal.WeierstrassJ

namespace Q484.Crystal
open WeierstrassCurve

variable {L : Type*} [Field L] (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectRing L p]

noncomputable def inverseTwists (E : WeierstrassCurve L) : ℕ → WeierstrassCurve L
  | 0 => E
  | n+1 => (inverseTwists E n).map (frobeniusEquiv L p).symm.toRingHom

instance inverseTwists_elliptic (E : WeierstrassCurve L) [E.IsElliptic] (n : ℕ) :
    (inverseTwists p E n).IsElliptic := by
  induction n with
  | zero => exact (inferInstance : E.IsElliptic)
  | succ n ih =>
    rw [inverseTwists]
    infer_instance

theorem inverseTwists_map (E : WeierstrassCurve L) (n : ℕ) :
    (inverseTwists p E (n+1)).map (frobeniusEquiv L p).toRingHom = inverseTwists p E n := by
  rw [inverseTwists]
  generalize inverseTwists p E n = W
  cases W
  simp [WeierstrassCurve.map]

theorem inverseTwists_j (E : WeierstrassCurve L) [E.IsElliptic] (n : ℕ) :
    (inverseTwists p E (n+1)).j ^ p = (inverseTwists p E n).j := by
  have h : ((inverseTwists p E (n+1)).map (frobeniusEquiv L p).toRingHom).j =
      (inverseTwists p E n).j :=
    j_eq_of_change _ _ 1 (by rw [one_smul,inverseTwists_map])
  rw [WeierstrassCurve.map_j] at h
  exact h

end Q484.Crystal
