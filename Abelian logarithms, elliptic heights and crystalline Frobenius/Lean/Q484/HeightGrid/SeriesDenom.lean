import Q484.HeightGrid.SeriesCut
import Q484.HeightGrid.NodesCost

namespace Q484.HeightGrid
open NumberField Q484.Height MvPolynomial
variable {F T V I J : Type} [Field F] [NumberField F]

theorem clearsGrid.dvd {d n : ℕ} {p : MvPolynomial V F} (h : clearsGrid d p)
    (hd : d ∣ n) : clearsGrid n p := by
  obtain ⟨k,rfl⟩ := hd
  obtain ⟨b,hb⟩ := h
  refine ⟨C (k : 𝓞 F) * b, ?_⟩
  rw [map_mul, map_C, ← hb]
  simp only [map_natCast, Nat.cast_mul, map_mul]
  ac_rfl

theorem clearsGrid.sum (n : ℕ) (s : Finset T) (f : T → MvPolynomial V F)
    (h : ∀ t ∈ s, clearsGrid n (f t)) : clearsGrid n (∑ t ∈ s, f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := h i (by simp)
    obtain ⟨a,ha⟩ := ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
    exact ⟨b+a, by rw [Finset.sum_insert hi, mul_add, hb, ha, map_add]⟩

def jetDenominator (base N c cut degree jet : ℕ) : ℕ :=
  base ^ (cut + degree + jet) * ((c+1)*cut).factorial * jet.factorial * N ^ (cut + degree + jet)

theorem jetDenominator_pos {base N : ℕ} (hb : 0 < base) (hN : 0 < N)
    (c cut degree jet : ℕ) : 0 < jetDenominator base N c cut degree jet := by
  unfold jetDenominator
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos hb _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)) (pow_pos hN _)

noncomputable def MarkSeries.term (S : MarkSeries I J F T) (x : I → F) (h : ℕ) (b : T) :=
  S.jet h b * ∏ j, smallCoordinate x (S.index h b j)

def MarkSeries.integralTerms (S : MarkSeries I J F T) (x : I → F)
    (base N c cut degree jet : ℕ) : Prop :=
  ∀ h ≤ cut, ∀ b ∈ S.terms h, ∃ (orders : List ℕ) (k u v : ℕ),
    (∀ j ∈ orders, 0 < j) ∧ orders.sum ≤ cut ∧ k ≤ jet ∧
    u ≤ cut + degree + jet ∧ v ≤ cut + degree + jet ∧
    clearsGrid (base ^ u * ((orders.map fun j => (c*j).factorial).prod * orders.length.factorial) *
      k.factorial * N ^ v) (S.term x h b)

theorem MarkSeries.integralTerms.clear {S : MarkSeries I J F T} {x : I → F}
    {base N c cut degree jet : ℕ} (h : S.integralTerms x base N c cut degree jet) :
    clearsGrid (jetDenominator base N c cut degree jet) (jetCut (S.layer x) cut) := by
  refine clearsGrid.sum _ (Finset.range (cut+1)) (S.layer x) ?_
  intro i hi
  refine clearsGrid.sum _ (S.terms i) (S.term x i) ?_
  intro b hb
  obtain ⟨orders,k,u,v,pos,hs,hk,hu,hv,hc⟩ :=
    h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) b hb
  exact hc.dvd (jet_common_denom orders c base N cut degree jet k u v pos hs hk hu hv)

end Q484.HeightGrid



