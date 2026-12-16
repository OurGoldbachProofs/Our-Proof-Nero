import Q484.Local.DiscSubstitution
import Q484.Local.DiscPowers
import Q484.Local.DiscJet

namespace Q484.Local
open MvPolynomial
noncomputable section

structure DiscMass (R : Type) [CommRing R] where
  val : R → ℕ
  zero : val 0 = 0
  one : val 1 ≤ 1
  add : ∀ a b, val (a+b) ≤ val a + val b
  sub : ∀ a b, val (a-b) ≤ val a + val b
  mul : ∀ a b, val (a*b) ≤ val a * val b

namespace DiscMass
variable {R σ ι : Type} [CommRing R] (m : DiscMass R)

def integers : DiscMass ℤ where
  val := Int.natAbs
  zero := rfl
  one := le_rfl
  add := Int.natAbs_add_le
  sub := fun a b => by simpa [sub_eq_add_neg] using Int.natAbs_add_le a (-b)
  mul := fun a b => (Int.natAbs_mul a b).le

def total (p : MvPolynomial σ R) := ∑ d ∈ p.support, m.val (p.coeff d)

theorem partial_le (p : MvPolynomial σ R) (s : Finset (σ →₀ ℕ)) :
    (∑ d ∈ s, m.val (p.coeff d)) ≤ m.total p := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ s ∪ p.support from Finset.subset_union_left)
    (f := fun d => m.val (p.coeff d)) (fun _ _ _ => Nat.zero_le _)
  refine h.trans (le_of_eq ?_)
  symm
  exact Finset.sum_subset Finset.subset_union_right fun d _ hd =>
    by rw [notMem_support_iff.mp hd, m.zero]

theorem total_add (p q : MvPolynomial σ R) :
    m.total (p+q) ≤ m.total p + m.total q := by
  unfold total
  change (∑ d ∈ (p+q).support, m.val (p.coeff d + q.coeff d)) ≤ _
  refine (Finset.sum_le_sum fun d _ => m.add (p.coeff d) (q.coeff d)).trans ?_
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (m.partial_le p _) (m.partial_le q _)

theorem total_sum (s : Finset ι) (f : ι → MvPolynomial σ R) :
    m.total (∑ i ∈ s, f i) ≤ ∑ i ∈ s, m.total (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [total]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (m.total_add _ _).trans (Nat.add_le_add le_rfl ih)

theorem total_monomial (d : σ →₀ ℕ) (a : R) :
    m.total (monomial d a) ≤ m.val a := by
  classical
  unfold total
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hb
    simp [coeff_monomial,hb,Ne.symm hb,m.zero]
  · intro hd
    rw [notMem_support_iff.mp hd,m.zero]

def poly (σ : Type) : DiscMass (MvPolynomial σ R) where
  val := m.total
  zero := by simp [total]
  one := (m.total_monomial (0 : σ →₀ ℕ) 1).trans m.one
  add := m.total_add
  sub := by
    intro p q
    unfold total
    simp only [coeff_sub]
    refine (Finset.sum_le_sum fun d _ => m.sub (p.coeff d) (q.coeff d)).trans ?_
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (m.partial_le p _) (m.partial_le q _)
  mul := by
    intro p q
    conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul]
    refine (m.total_sum _ _).trans ?_
    conv_rhs => unfold total; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (m.total_sum _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [monomial_mul_monomial]
    exact (m.total_monomial _ _).trans (m.mul _ _)

theorem coeff (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    m.val (p.coeff d) ≤ (m.poly σ).val p := by
  change m.val (p.coeff d) ≤ m.total p
  simpa using m.partial_le p {d}

theorem var (i : σ) : (m.poly σ).val (X i) ≤ 1 :=
  (m.total_monomial (Finsupp.single i 1) 1).trans m.one

theorem const (a : R) : (m.poly σ).val (C a) ≤ m.val a :=
  m.total_monomial 0 a

theorem sum_le (s : Finset ι) (f : ι → R) (B : ℕ) (h : ∀ i, m.val (f i) ≤ B) :
    m.val (∑ i ∈ s, f i) ≤ s.card * B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m.zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm _ B]
    exact (m.add _ _).trans (Nat.add_le_add (h i) ih)

theorem prod_pow (s : Finset ι) (f : ι → R) (k : ι → ℕ) (B : ℕ)
    (h : ∀ i, m.val (f i) ≤ B) :
    m.val (∏ i ∈ s, (f i)^k i) ≤ B^(∑ i ∈ s, k i) := by
  classical
  have hp (i : ι) (n : ℕ) : m.val ((f i)^n) ≤ B^n := by
    induction n with
    | zero => simpa using m.one
    | succ n ih =>
      rw [pow_succ,pow_succ]
      exact (m.mul _ _).trans (Nat.mul_le_mul ih (h i))
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,pow_add]
    exact (m.mul _ _).trans (Nat.mul_le_mul (hp _ _) ih)

end DiscMass

variable {n l : ℕ} {T : Type}
    (h : Fin l ≃ Unit ⊕ (Option (Fin n) × Fin n)) (k : Fin l → ℕ) (x : T)

theorem discSubstitution_mass (i : Fin l) :
    (((DiscMass.integers.poly T).poly (Fin n ⊕ (Fin n × Fin n))).poly (Fin l ⊕ Fin n)).val
      (discSubstitution h (X x : MvPolynomial T ℤ) i) ≤ 2*n+3 := by
  let m := DiscMass.integers.poly T
  let b := m.poly (Fin n ⊕ (Fin n × Fin n))
  let a := b.poly (Fin l ⊕ Fin n)
  obtain ⟨u,rfl⟩ := h.symm.surjective i
  rcases u with ⟨⟩ | ⟨_ | c,r⟩ <;> simp only [discSubstitution, Equiv.apply_symm_apply]
  · exact (b.var _).trans (by omega)
  · refine (a.add _ _).trans (le_trans (Nat.add_le_add (d := 2) (a.sum_le _ _ 2 ?_) ?_) ?_)
    · intro j
      exact (a.mul _ _).trans (Nat.mul_le_mul ((b.const _).trans (m.var _))
        ((a.sub _ _).trans (Nat.add_le_add (b.var _)
          ((a.mul _ _).trans (Nat.mul_le_mul ((b.const _).trans (m.var _)) (b.var _))))))
    · exact (a.mul _ _).trans (Nat.mul_le_mul
        ((a.add _ _).trans (Nat.add_le_add ((b.const _).trans ((m.const _).trans
          (DiscMass.integers.var x))) (b.var _))) (b.var _))
    · simp only [Finset.card_univ, Fintype.card_fin]; omega
  · refine (a.sum_le _ _ 1 ?_).trans ?_
    · intro j
      exact (a.mul _ _).trans (Nat.mul_le_mul ((b.const _).trans (m.var _)) (b.var _))
    · simp only [Finset.card_univ, Fintype.card_fin]; omega

theorem discMonomial_natAbs (a : (Fin l ⊕ Fin n) →₀ ℕ)
    (b : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) (c : T →₀ ℕ) :
    ((((discMonomial (discSubstitution h (X x : MvPolynomial T ℤ)) k).coeff a).coeff b).coeff c).natAbs
      ≤ (2*n+3)^(∑ i,k i) := by
  let m := DiscMass.integers.poly T
  let t := m.poly (Fin n ⊕ (Fin n × Fin n))
  exact (DiscMass.integers.coeff _ c).trans ((m.coeff _ b).trans ((t.coeff _ a).trans
    ((t.poly (Fin l ⊕ Fin n)).prod_pow Finset.univ _ k _ (discSubstitution_mass h x))))

theorem discWeight_natAbs (j : Fin l → ℕ) (a : Fin n → ℕ)
    (b : (Fin n ⊕ (Fin n × Fin n)) →₀ ℕ) (c : Unit →₀ ℕ) :
    (((discWeight h (X () : MvPolynomial Unit ℤ) k j a).coeff b).coeff c).natAbs
      ≤ (2*n+3)^(∑ i,k i) := by
  let m := DiscMass.integers.poly Unit
  let t := m.poly (Fin n ⊕ (Fin n × Fin n))
  refine (DiscMass.integers.coeff _ c).trans ((m.coeff _ b).trans ?_)
  unfold discWeight
  refine (t.mul _ _).trans ?_
  have hm := (t.poly (Fin l ⊕ Fin n)).prod_pow Finset.univ _ k _ (discSubstitution_mass h ())
  have hp := t.prod_pow Finset.univ (fun u : Fin n => X (Sum.inl u)) a 1
    (fun u => m.var _)
  rw [one_pow] at hp
  exact (Nat.mul_le_mul ((t.coeff _ (discIndex j a)).trans hm) hp).trans (by rw [mul_one])

end
end Q484.Local

