import Q484.Local.DiscJet
import Q484.Local.DiscPowers

namespace Q484.Local
open MvPolynomial
open scoped Classical
noncomputable section

variable {F σ V : Type} [CommRing F]

private def discBound (p : MvPolynomial V (MvPolynomial Unit F)) (b : ℕ) :=
  ∀ e, (p.coeff e).totalDegree ≤ b

private def discOuter (p : MvPolynomial σ (MvPolynomial V (MvPolynomial Unit F))) (b : ℕ) :=
  ∀ e, discBound (p.coeff e) b

private theorem discBound_sum {ι : Type} {s : Finset ι}
    {p : ι → MvPolynomial V (MvPolynomial Unit F)} {b : ℕ}
    (h : ∀ i ∈ s, discBound (p i) b) : discBound (∑ i ∈ s, p i) b := by
  intro e
  rw [MvPolynomial.coeff_sum]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => h i hi e)

private theorem discBound_mul {p q : MvPolynomial V (MvPolynomial Unit F)} {a b : ℕ}
    (hp : discBound p a) (hq : discBound q b) : discBound (p*q) (a+b) := by
  intro e
  rw [MvPolynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp i.1) (hq i.2)))

private theorem discBound_X (i : V) : discBound (F := F) (X i) 0 := by
  intro e
  rw [coeff_X]
  split <;> simp

private theorem discBound_one : discBound (F := F) (V := V) 1 0 := by
  intro e
  rw [coeff_one]
  split <;> simp

private theorem discBound_prod {ι : Type} (s : Finset ι)
    (p : ι → MvPolynomial V (MvPolynomial Unit F)) (h : ∀ i, discBound (p i) 0) :
    discBound (∏ i ∈ s, p i) 0 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact discBound_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact discBound_mul (h i) ih

private theorem discBound_pow {p : MvPolynomial V (MvPolynomial Unit F)}
    (h : discBound p 0) (m : ℕ) : discBound (p^m) 0 := by
  induction m with
  | zero => rw [pow_zero]; exact discBound_one
  | succ m ih => rw [pow_succ]; exact discBound_mul ih h

variable {p q : MvPolynomial σ (MvPolynomial V (MvPolynomial Unit F))} {a b : ℕ}

private theorem discOuter_mul (hp : discOuter p a) (hq : discOuter q b) :
    discOuter (p*q) (a+b) := by
  intro e
  rw [MvPolynomial.coeff_mul]
  exact discBound_sum fun i _ => discBound_mul (hp i.1) (hq i.2)

private theorem discOuter_add (hp : discOuter p a) (hq : discOuter q b) :
    discOuter (p+q) (max a b) := by
  intro e f
  exact (totalDegree_add ((p.coeff e).coeff f) ((q.coeff e).coeff f)).trans
    (max_le_max (hp e f) (hq e f))

private theorem discOuter_sub (hp : discOuter p a) (hq : discOuter q b) :
    discOuter (p-q) (max a b) := by
  intro e f
  rw [coeff_sub, coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le_max (hp e f) (hq e f))

private theorem discOuter_sum {ι : Type} {s : Finset ι}
    {z : ι → MvPolynomial σ (MvPolynomial V (MvPolynomial Unit F))}
    (h : ∀ i ∈ s, discOuter (z i) a) : discOuter (∑ i ∈ s, z i) a := by
  intro e
  rw [MvPolynomial.coeff_sum]
  exact discBound_sum fun i hi => h i hi e

private theorem discOuter_C {r : MvPolynomial V (MvPolynomial Unit F)}
    (hr : discBound r a) : discOuter (σ := σ) (C r) a := by
  intro e
  rw [coeff_C]
  split
  · exact hr
  · intro f; simp

private theorem discOuter_X (i : σ) : discOuter (F := F) (V := V) (X i) 0 := by
  intro e
  rw [coeff_X]
  split
  · exact discBound_one
  · intro f; simp

private theorem discOuter_pow (hp : discOuter p 1) (m : ℕ) : discOuter (p^m) m := by
  induction m with
  | zero =>
    rw [pow_zero, ← map_one (C : MvPolynomial V (MvPolynomial Unit F) →+* MvPolynomial σ (MvPolynomial V (MvPolynomial Unit F)))]
    exact discOuter_C discBound_one
  | succ m ih => rw [pow_succ]; exact discOuter_mul ih hp

variable {n l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n))

theorem discSubstitution_degree (i : Fin l) (e : (Fin l ⊕ Fin n) →₀ ℕ)
    (f : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    (((discSubstitution h (X () : MvPolynomial Unit F) i).coeff e).coeff f).totalDegree ≤ 1 := by
  have hx : (X () : MvPolynomial Unit F).totalDegree ≤ 1 := by
    by_cases H : Nontrivial F
    · exact (totalDegree_X _).le
    · haveI := not_nontrivial_iff_subsingleton.mp H
      rw [Subsingleton.elim (X () : MvPolynomial Unit F) 0]
      simp
  have hcx : discBound (V := Fin n ⊕ (Fin n × Fin n)) (C (X () : MvPolynomial Unit F)) 1 := by
    intro m
    rw [coeff_C]
    split
    · exact hx
    · simp
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with ⟨⟩ | ⟨_ | c,r⟩
  · simp only [discSubstitution, Equiv.apply_symm_apply]
    exact (discOuter_X (F := F) (Sum.inl (h.symm (.inl ()))) e f).trans (Nat.zero_le _)
  · suffices discOuter (discSubstitution h (X () : MvPolynomial Unit F) (h.symm (.inr (none,r)))) 1 from this e f
    simp only [discSubstitution, Equiv.apply_symm_apply]
    refine discOuter_add (a := 0) (b := 1) ?_ ?_
    · refine discOuter_sum fun j _ => ?_
      exact discOuter_mul (discOuter_C (discBound_X _))
        (discOuter_sub (discOuter_X _) (discOuter_mul (discOuter_C (discBound_X _)) (discOuter_X _)))
    · exact discOuter_mul (discOuter_add (discOuter_C hcx) (discOuter_X _)) (discOuter_X _)
  · suffices discOuter (discSubstitution h (X () : MvPolynomial Unit F) (h.symm (.inr (some c,r)))) 0 from
      (this e f).trans (Nat.zero_le _)
    simp only [discSubstitution, Equiv.apply_symm_apply]
    exact discOuter_sum fun _ _ => discOuter_mul (discOuter_C (discBound_X _)) (discOuter_X _)

theorem discMonomial_degree (k : Fin l → ℕ) (e : (Fin l ⊕ Fin n) →₀ ℕ)
    (f : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    (((discMonomial (discSubstitution h (X () : MvPolynomial Unit F)) k).coeff e).coeff f).totalDegree ≤
      ∑ i, k i := by
  suffices ∀ s : Finset (Fin l), discOuter
      (∏ i ∈ s, discSubstitution h (X () : MvPolynomial Unit F) i ^ k i) (∑ i ∈ s, k i) from
    this Finset.univ e f
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    intro d
    rw [coeff_one]
    split
    · exact discBound_one
    · intro m; simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact discOuter_mul (discOuter_pow (p := discSubstitution h (X () : MvPolynomial Unit F) i) (discSubstitution_degree (F := F) h i) (k i)) ih

theorem discWeight_degree (k j : Fin l → ℕ) (a : Fin n → ℕ)
    (e : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) :
    ((discWeight h (X () : MvPolynomial Unit F) k j a).coeff e).totalDegree ≤ ∑ i, k i := by
  exact discBound_mul (p := (discMonomial (discSubstitution h (X () : MvPolynomial Unit F)) k).coeff
    (discIndex j a)) (q := ∏ u, X (Sum.inl u) ^ a u) (a := ∑ i, k i) (b := 0)
    (discMonomial_degree h k (discIndex j a))
    (discBound_prod _ _ fun u => discBound_pow (discBound_X _) (a u)) e

end
end Q484.Local
