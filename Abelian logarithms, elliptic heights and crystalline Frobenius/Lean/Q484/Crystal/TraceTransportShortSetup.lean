import Q484.Crystal.TraceTransportShortRates
import Q484.Crystal.TraceTransportShortBasis

namespace Q484.Crystal
open WeierstrassCurve
variable {S : Type*} [CommRing S] [Algebra ℚ S]

private theorem short_inverse (n : ℕ) (hn : n ≠ 0) : ∃ r : S, (n : S)*r = 1 := by
  have a : IsUnit (n : ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)
  have b : IsUnit (n : S) := by simpa only [map_natCast] using a.map (algebraMap ℚ S)
  obtain ⟨v,hv⟩ := b
  exact ⟨↑(v⁻¹),by rw [← hv]; exact v.mul_inv⟩

theorem trace_transport_short_setup (ε : S) (E W : WeierstrassCurve.Affine S)
    [E.IsElliptic] [W.IsElliptic]
    (hEW : E.map (Ideal.Quotient.mk (Ideal.span {ε})) = W.map (Ideal.Quotient.mk (Ideal.span {ε}))) :
    let I := Ideal.span {ε}
    ∃ c c' A B A' B' α β t k h : S,
      12*c = E.b₂ ∧ 12*c' = W.b₂ ∧ A = 12*c^2-2*E.b₄ ∧ B = 4*c^3-A*c-E.b₆ ∧
      A' = 12*c'^2-2*W.b₄ ∧ B' = 4*c'^3-A'*c'-W.b₆ ∧
      α ∈ I ∧ β ∈ I ∧ t ∈ I ∧ 3*t = A*β ∧ A'-A = -4*α*A-6*β*B ∧
      B'-B = -6*α*B-A*t ∧ 4*k = β ∧ 4*h = t ∧ 3*h = A*k ∧ c'-c ∈ I := by
  intro I
  let π := Ideal.Quotient.mk I
  have h₂ : π W.b₂ = π E.b₂ := by
    simpa only [Affine.map,map_b₂] using congrArg WeierstrassCurve.b₂ hEW.symm
  have h₄ : π W.b₄ = π E.b₄ := by
    simpa only [Affine.map,map_b₄] using congrArg WeierstrassCurve.b₄ hEW.symm
  have h₆ : π W.b₆ = π E.b₆ := by
    simpa only [Affine.map,map_b₆] using congrArg WeierstrassCurve.b₆ hEW.symm
  obtain ⟨r,hr⟩ : ∃ r : S, 12*r = 1 := by
    simpa only [Nat.cast_ofNat] using short_inverse (S := S) 12 (by decide)
  obtain ⟨s,hs⟩ : ∃ s : S, 4*s = 1 := by
    simpa only [Nat.cast_ofNat] using short_inverse (S := S) 4 (by decide)
  let c := r*E.b₂
  let c' := r*W.b₂
  let A := 12*c^2-2*E.b₄
  let A' := 12*c'^2-2*W.b₄
  let B := 4*c^3-A*c-E.b₆
  let B' := 4*c'^3-A'*c'-W.b₆
  have hc : 12*c = E.b₂ := by rw [show c = r*E.b₂ from rfl,← mul_assoc,hr,one_mul]
  have hc' : 12*c' = W.b₂ := by rw [show c' = r*W.b₂ from rfl,← mul_assoc,hr,one_mul]
  have ec : π c' = π c := by simp only [c',c,map_mul,h₂]
  have ea : π A' = π A := by simp only [A',A,map_sub,map_mul,map_pow,ec,h₄]
  have eb : π B' = π B := by simp only [B',B,map_sub,map_mul,map_pow,ec,ea,h₆]
  obtain ⟨α,β,t,ha,hb,ht,et,da,db⟩ := trace_transport_short_rates I A B A' B'
    (trace_transport_short_basis E c hc).1 (Ideal.Quotient.eq.mp ea) (Ideal.Quotient.eq.mp eb)
  refine ⟨c,c',A,B,A',B',α,β,t,s*β,s*t,hc,hc',rfl,rfl,rfl,rfl,ha,hb,ht,et,da,db,
    ?_,?_,?_,Ideal.Quotient.eq.mp ec⟩
  · rw [← mul_assoc,hs,one_mul]
  · rw [← mul_assoc,hs,one_mul]
  · rw [mul_left_comm,et,mul_left_comm s]

end Q484.Crystal
