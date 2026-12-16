import Q473Plus.Volume.FreeCuts
import Q473Plus.Volume.UniformLogs

namespace Q473Plus.Volume
open scoped Classical

variable {G J S : Type} [CommGroup G] [CommRing S]

noncomputable def FixedCone.ofFreeCuts {r d m : ℕ} {residual : S}
    (w : Fin r → Fin d → ℕ) (a : Fin d) (nw : ∃ i, 0 < w i a)
    (T : Fin r → G) (c : J → G →* Multiplicative ℤ)
    (detect : ∀ g, IsOfFinOrder g ↔ ∀ j, (c j g).toAdd = 0)
    (sign : ∀ j, (∀ i, 0 ≤ (c j (T i)).toAdd) ∨ (∀ i, (c j (T i)).toAdd ≤ 0))
    (finite : IsOfFinOrder (∏ i, T i ^ w i a))
    (z : Fin d → S) (u : Fin r → S) (coefficient : S)
    (frame : residual =
      (∏ i ∈ Finset.univ.filter (fun i => IsOfFinOrder (T i)),
        Cartier.toricCoordinates w z u i ^ m) * coefficient) :
    FixedCone S (z a) m residual := by
  have power := uniform_log_exponent T
  let v : Fin r → J → ℚ := fun i j => ((c j (T i)).toAdd : ℚ)
  have hz : (∑ i, (w i a : ℚ) • v i) = 0 := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
    exact_mod_cast (finite_ray_iff_free_cuts c detect T (fun i => w i a)).mp finite j
  refine {
    r := r
    d := d
    w := w
    a := a
    nonzero := nw
    V := J → ℚ
    κ := J
    v := v
    forms := fun j => LinearMap.proj j
    sign := ?_
    zero := fun j => by rw [hz, map_zero]
    G := G
    T := T
    b := power.choose
    hb := power.choose_spec.1
    log_zero := ?_
    z := z
    parameter := rfl
    u := u
    coefficient := coefficient
    local_frame := frame }
  · intro j
    rcases sign j with h | h
    · left
      intro i
      change 0 ≤ ((c j (T i)).toAdd : ℚ)
      exact_mod_cast h i
    · right
      intro i
      change ((c j (T i)).toAdd : ℚ) ≤ 0
      exact_mod_cast h i
  · intro i hi
    apply power.choose_spec.2.2 i
    apply (detect _).mpr
    intro j
    have h : ((c j (T i)).toAdd : ℚ) = 0 := hi j
    exact_mod_cast h

end Q473Plus.Volume
