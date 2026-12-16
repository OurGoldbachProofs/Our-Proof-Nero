import Q484.HeightGrid.MarkProduct
import Q484.HeightGrid.SeriesDenom

namespace Q484.HeightGrid
open MvPolynomial NumberField
variable {I J T U F K : Type} [Field F] [NormedField K]

theorem MarkSeries.multiply_gauss (P : MarkSeries I J F T) (Q : MarkSeries I J F U)
    (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (hR : ∀ i, 0 ≤ R i)
    {A B : ℝ}
    (hp : ∀ a, ∀ t ∈ P.terms a, ‖φ (P.jet a t)‖ * ∏ i, R (P.index a t i) ≤ A)
    (hq : ∀ a, ∀ t ∈ Q.terms a, ‖φ (Q.jet a t)‖ * ∏ i, R (Q.index a t i) ≤ B)
    (h : ℕ) (b : Σ _ : ℕ, T × U) (hb : b ∈ (P.multiply Q).terms h) :
    ‖φ ((P.multiply Q).jet h b)‖ * ∏ i, R ((P.multiply Q).index h b i) ≤ A * B := by
  rcases b with ⟨a,t,u⟩
  obtain ⟨ha,ht,hu⟩ := (show a ≤ h ∧ t ∈ P.terms a ∧ u ∈ Q.terms (h-a) by
    simpa [MarkSeries.multiply, Nat.lt_succ_iff] using hb)
  rw [P.multiply_prod Q R h a ha t u]
  change ‖φ (P.jet a t * Q.jet (h-a) u)‖ * _ ≤ _
  rw [map_mul, norm_mul, mul_mul_mul_comm]
  have h₁ := hp a t ht
  have h₂ := hq (h-a) u hu
  exact mul_le_mul h₁ h₂ (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => hR _))
    ((mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => hR _)).trans h₁)

variable [NumberField F]

theorem clearsGrid.mul {V : Type} {p q : MvPolynomial V F} {a b : ℕ}
    (h : clearsGrid a p) (g : clearsGrid b q) : clearsGrid (a*b) (p*q) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  refine ⟨x*y, ?_⟩
  rw [map_mul, ← hx, ← hy, Nat.cast_mul, map_mul]
  ac_rfl

def MarkSeries.layerIntegral (P : MarkSeries I J F T) (c : I → F)
    (base N factor cut degree jet : ℕ) : Prop :=
  ∀ h ≤ cut, ∀ b ∈ P.terms h, ∃ (orders : List ℕ) (k u v : ℕ),
    (∀ j ∈ orders, 0 < j) ∧ orders.sum ≤ h ∧ k ≤ jet ∧
    u ≤ h + degree + jet ∧ v ≤ h + degree + jet ∧
    clearsGrid (base ^ u * ((orders.map fun j => (factor*j).factorial).prod * orders.length.factorial) *
      k.factorial * N ^ v) (P.term c h b)

theorem MarkSeries.layerIntegral.toIntegral {P : MarkSeries I J F T} {c : I → F}
    {base N factor cut degree jet : ℕ} (hp : P.layerIntegral c base N factor cut degree jet) :
    P.integralTerms c base N factor cut degree jet := by
  intro h hh b hb
  obtain ⟨l,k,u,v,hl,hs,hk,hu,hv,hc⟩ := hp h hh b hb
  exact ⟨l,k,u,v,hl,hs.trans hh,hk,by omega,by omega,hc⟩

theorem MarkSeries.layerIntegral.multiply {P : MarkSeries I J F T} {Q : MarkSeries I J F U}
    {c : I → F} {base N factor cut d e p q : ℕ}
    (hp : P.layerIntegral c base N factor cut d p)
    (hq : Q.layerIntegral c base N factor cut e q) :
    (P.multiply Q).layerIntegral c base N factor cut (d+e) (p+q) := by
  intro h hh b hb
  rcases b with ⟨a,t,u⟩
  obtain ⟨ha,ht,hu⟩ := (show a ≤ h ∧ t ∈ P.terms a ∧ u ∈ Q.terms (h-a) by
    simpa [MarkSeries.multiply, Nat.lt_succ_iff] using hb)
  obtain ⟨l,k,x,y,hl,hs,hk,hx,hy,hc⟩ := hp a (by omega) t ht
  obtain ⟨l',k',x',y',hl',hs',hk',hx',hy',hc'⟩ := hq (h-a) (by omega) u hu
  refine ⟨l++l',k+k',x+x',y+y',?_,by rw [List.sum_append]; omega,by omega,by omega,by omega,?_⟩
  · intro i hi
    exact (List.mem_append.mp hi).elim (hl i) (hl' i)
  · have heq : (P.multiply Q).term c h ⟨a,t,u⟩ = P.term c a t * Q.term c (h-a) u := by
      unfold MarkSeries.term
      rw [P.multiply_prod Q (smallCoordinate c) h a ha t u]
      exact mul_mul_mul_comm _ _ _ _
    rw [heq, List.map_append, List.prod_append, List.length_append, pow_add, pow_add]
    apply (hc.mul hc').dvd
    obtain ⟨r,hr⟩ := Nat.factorial_mul_factorial_dvd_factorial_add l.length l'.length
    obtain ⟨s,hs⟩ := Nat.factorial_mul_factorial_dvd_factorial_add k k'
    refine ⟨r*s, ?_⟩
    rw [hr, hs]
    ac_rfl

end Q484.HeightGrid
