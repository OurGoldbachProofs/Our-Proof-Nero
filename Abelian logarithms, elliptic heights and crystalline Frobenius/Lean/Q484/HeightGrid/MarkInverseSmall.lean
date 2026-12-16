import Q484.HeightGrid.MarkInverseRegroup

namespace Q484.HeightGrid
open NumberField MvPolynomial
open scoped Classical
noncomputable section
variable {F K I J S T : Type} [Field F] [NormedField K] {L : ℕ}

def xiSmall (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F) :
    MarkSeries I J F (Σ n : ℕ, Fin n → Fin (L+1)) where
  terms h := (Finset.range h).sigma fun n =>
    (Finset.univ : Finset (Fin n → Fin (L+1))).filter (fun w => xiOrder w = h)
  jet _ b := C (-(∏ j, a (b.2 j)))
  index _ b j := if j.val < b.1+1 then .inr i else ξ

theorem xiSmall_prod (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F)
    {D : Type} [CommMonoid D] (g : MarkParam I J → D) {n h : ℕ}
    (w : Fin n → Fin (L+1)) (hw : xiOrder w = h) :
    (∏ j, g ((xiSmall i ξ a).index h ⟨n,w⟩ j)) =
      g (.inr i)^(n+1) * g ξ^(∑ j, (w j).val) := by
  subst h
  unfold xiOrder
  rw [Fin.prod_univ_add]
  apply congrArg₂ (· * ·)
  · simp [xiSmall, show ∀ j : Fin (n+1), j.val ≤ n from fun j => Nat.le_of_lt_succ j.isLt]
  · simp [xiSmall, show ∀ j : ℕ, ¬ n + 1 + j ≤ n by intro j; omega]

theorem xiSmall_layer (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F)
    (c : I → F) (σ : F →+* K) (x : MarkParam I J → K)
    (hxξ : eval x (MvPolynomial.map σ (smallCoordinate c ξ)) = x ξ) (h : ℕ) :
    eval x (MvPolynomial.map σ ((xiSmall i ξ a).layer c h)) =
      xiRegroup (L := L) (fun n w => -(∏ j, σ (a (w j))) *
        (σ (c i)^(n+1) * x ξ^(∑ j, (w j).val))) h := by
  unfold MarkSeries.layer markedLayer xiRegroup
  rw [show (xiSmall i ξ a).terms h =
    (Finset.range h).sigma (fun n => (Finset.univ : Finset (Fin n → Fin (L+1))).filter
      (fun w => xiOrder w = h)) from rfl, Finset.sum_sigma, map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [map_sum, map_sum, ← Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro w hw
  rw [xiSmall_prod i ξ a (smallCoordinate c) w (Finset.mem_filter.mp hw).2]
  simp only [map_mul, map_pow, hxξ]
  simp [xiSmall, smallCoordinate]

variable [NumberField F]
variable {base N u v u' v' : ℕ}

theorem xiSmall_integral
    (i : I) (ξ : MarkParam I J) (a : Fin (L+1) → F) (c : I → F)
    (hx : ∀ j, ∃ z : 𝓞 F,
      ((base^(j.val+u) * j.val.factorial * N^(j.val+v) : ℕ) : F) * a j = algebraMap (𝓞 F) F z)
    (hc : ∃ z : 𝓞 F, ((base^u' * N^v' : ℕ) : F) * c i = algebraMap (𝓞 F) F z)
    (hu : u+u' ≤ 1) (hv : v+v' ≤ 1) (factor cut : ℕ) (hf : 1 ≤ factor)
    (hξ : clearsGrid 1 (smallCoordinate c ξ)) :
    (xiSmall i ξ a).layerIntegral c base N factor cut 0 0 := by
  intro h _ b hb
  rcases b with ⟨n,w⟩
  have hw := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).2).2
  have he : n+1 + (∑ j, (w j).val) = h := hw
  have hprod (s : Finset (Fin n)) :
      clearsGrid (base^((∑ j ∈ s, (w j).val) + s.card*u) *
        (∑ j ∈ s, (w j).val).factorial * N^((∑ j ∈ s, (w j).val) + s.card*v))
        (C (∏ j ∈ s, a (w j)) : MvPolynomial (MarkParam I J) F) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | @insert j s hj ih =>
      have hh : clearsGrid (base^((w j).val+u) * (w j).val.factorial * N^((w j).val+v))
          (C (a (w j)) : MvPolynomial (MarkParam I J) F) := by
        obtain ⟨z,hz⟩ := hx (w j)
        exact ⟨C z, by rw [← map_mul, hz, map_C]⟩
      rw [Finset.prod_insert hj, map_mul, Finset.sum_insert hj, Finset.card_insert_of_notMem hj,
        Nat.succ_mul, Nat.succ_mul]
      apply (hh.mul ih).dvd
      obtain ⟨r,hr⟩ := Nat.factorial_mul_factorial_dvd_factorial_add (w j).val (∑ b ∈ s, (w b).val)
      refine ⟨r, ?_⟩
      rw [hr]
      simp only [pow_add]
      ac_rfl
  have hconst : clearsGrid (base^u' * N^v') (C (c i) : MvPolynomial (MarkParam I J) F) := by
    obtain ⟨z,hz⟩ := hc
    exact ⟨C z, by rw [← map_mul, hz, map_C]⟩
  have hp := hprod Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hp
  have hle (p q : ℕ) (hpq : p+q ≤ 1) :
      (∑ j, (w j).val)+n*p+q*(n+1) ≤ h + 0 + 0 := by
    have h₃ := Nat.mul_le_mul_left (n+1) hpq
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (n+1) q, Nat.succ_mul] at h₃
    omega
  refine ⟨[h], 0, (∑ j, (w j).val)+n*u+u'*(n+1), (∑ j, (w j).val)+n*v+v'*(n+1),
    by simp; omega, by simp, le_rfl, hle _ _ hu, hle _ _ hv, ?_⟩
  unfold MarkSeries.term
  rw [xiSmall_prod i ξ a (smallCoordinate c) w hw]
  have H := hp.neg.mul ((hconst.pow (n+1)).mul (hξ.pow (∑ j, (w j).val)))
  simp only [mul_pow, ← pow_mul, one_pow, mul_one] at H
  simp only [xiSmall, map_neg, smallCoordinate, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, List.length_cons, List.length_nil, Nat.factorial_zero, Nat.factorial_one, mul_one]
  apply H.dvd
  obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial
    (show (∑ j, (w j).val) ≤ factor*h from le_trans (by omega : (∑ j, (w j).val) ≤ h)
      (Nat.le_mul_of_pos_left h hf))
  refine ⟨r, ?_⟩
  rw [hr, pow_add, pow_add N]
  ac_rfl

end
end Q484.HeightGrid
