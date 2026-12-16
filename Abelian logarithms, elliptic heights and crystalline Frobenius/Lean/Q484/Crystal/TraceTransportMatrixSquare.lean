import Q484.Crystal.TraceTransportMatrixAction

namespace Q484.Crystal
universe u
variable {R : Type u} [CommRing R] {D₀ : Ideal R} {g : DividedPowers D₀}
  {N p r s : ℕ}

theorem TraceFrobAction.matrix_comp_eq
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    {a b c : ℕ} (P : TraceFrobAction g N B W a) (Q : TraceFrobAction g N A B b)
    (H : TraceFrobAction g N A W c) (ha : a = p^s) (hb : b = p^r) (hc : c = p^(r+s)) :
    H.matrix = P.matrix * Q.matrix := by
  subst a b c
  exact TraceFrobAction.matrix_comp P Q H

theorem TraceFrobAction.matrix_square
    {Aδ Wδ A₀ W₀ : WeierstrassCurve.Affine R}
    [Aδ.IsElliptic] [Wδ.IsElliptic] [A₀.IsElliptic] [W₀.IsElliptic]
    (Fδ : TraceFrobAction g N Aδ Wδ (p^r)) (F₀ : TraceFrobAction g N A₀ W₀ (p^r))
    (MA : TraceFrobAction g N A₀ Aδ 1) (MW : TraceFrobAction g N W₀ Wδ 1)
    (H : TraceFrobAction g N A₀ Wδ (p^r)) :
    Fδ.matrix * MA.matrix = MW.matrix * F₀.matrix := by
  have left := TraceFrobAction.matrix_comp_eq (p := p) (r := 0) (s := r)
    Fδ MA H rfl (pow_zero p).symm (by rw [zero_add])
  have right := TraceFrobAction.matrix_comp_eq (p := p) (r := r) (s := 0)
    MW F₀ H (pow_zero p).symm rfl (by rw [add_zero])
  exact left.symm.trans right

end Q484.Crystal
