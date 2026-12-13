import GapsSieveHarmBase
open Finset
namespace Gaps.Sieve
variable {W X d e : ℕ} {D : Finset ℕ}

def eraseD (D : Finset ℕ) (d : ℕ) := ∏ p ∈ d.primeFactors \ D, p

theorem eraseD_factors (D : Finset ℕ) (d : ℕ) :
    (eraseD D d).primeFactors = d.primeFactors \ D :=
  Nat.primeFactors_prod (fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)

theorem eraseD_empty (hd : d ∈ support W X) : eraseD ∅ d = d := by
  rw [eraseD, sdiff_empty, Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2.1]

theorem eraseD_mem (D : Finset ℕ) (hd : d ∈ support W X) :
    eraseD D d ∈ support W X := by
  obtain ⟨hi,sq,c⟩ := mem_filter.mp hd
  have dv : eraseD D d ∣ d := by
    have h := prod_dvd_prod_of_subset (d.primeFactors \ D) d.primeFactors
      (fun p => p) sdiff_subset
    rwa [Nat.prod_primeFactors_of_squarefree sq] at h
  have s := sq.squarefree_of_dvd dv
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero s.ne_zero,
    (Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) dv).trans (mem_Icc.mp hi).2⟩,
    s,c.coprime_dvd_left dv⟩

theorem eraseD_inj (hd : d ∈ support W X) (he : e ∈ support W X)
    (heq : eraseD D d = eraseD D e) (h : ∀ p ∈ D, p ∣ d ↔ p ∣ e) : d = e := by
  have sd := (mem_filter.mp hd).2.1
  have se := (mem_filter.mp he).2.1
  have eq := congrArg Nat.primeFactors heq
  rw [eraseD_factors,eraseD_factors] at eq
  suffices d.primeFactors = e.primeFactors by
    rw [← Nat.prod_primeFactors_of_squarefree sd,this,Nat.prod_primeFactors_of_squarefree se]
  ext p
  by_cases hp : p ∈ D
  · simp [Nat.mem_primeFactors, h p hp, sd.ne_zero, se.ne_zero]
  · simpa [hp] using (Finset.ext_iff.mp eq p)

variable (P D : Finset ℕ)
private theorem eraseD_filter
    (hP : ∀ p : ℕ, p.Prime → p ≤ X → p.Coprime W → p ∈ P)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : d ∈ support W X) :
    (eraseD D d).primeFactors = (P \ D).filter (fun p => p ∣ d) := by
  obtain ⟨hi,sq,c⟩ := mem_filter.mp hd
  rw [eraseD_factors]
  ext p
  simp only [mem_sdiff,mem_filter,Nat.mem_primeFactors]
  exact ⟨fun ⟨⟨a,b,f⟩,z⟩ => ⟨⟨hP p a ((Nat.le_of_dvd (Nat.pos_of_ne_zero f) b).trans
    (mem_Icc.mp hi).2) (c.coprime_dvd_left b),z⟩,b⟩,
    fun ⟨⟨a,z⟩,b⟩ => ⟨⟨hp p a,b,sq.ne_zero⟩,z⟩⟩

theorem eraseD_eq_iff
    (hP : ∀ p : ℕ, p.Prime → p ≤ X → p.Coprime W → p ∈ P)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : d ∈ support W X) (he : e ∈ support W X) :
    eraseD D d = eraseD D e ↔ ∀ p ∈ P \ D, p ∣ d ↔ p ∣ e := by
  constructor
  · intro h p hmem
    have eq := congrArg Nat.primeFactors h
    rw [eraseD_filter P D hP hp hd,eraseD_filter P D hP hp he] at eq
    simpa only [mem_filter,hmem,true_and] using (Finset.ext_iff.mp eq p)
  · intro h
    have eq : (eraseD D d).primeFactors = (eraseD D e).primeFactors := by
      rw [eraseD_filter P D hP hp hd,eraseD_filter P D hP hp he]
      exact filter_congr h
    rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp (eraseD_mem D hd)).2.1,
      eq,Nat.prod_primeFactors_of_squarefree (mem_filter.mp (eraseD_mem D he)).2.1]

private theorem totSF {n : ℕ} (hs : Squarefree n) :
    n.totient = ∏ p ∈ n.primeFactors, (p-1) := by
  rw [Nat.totient_eq_prod_factorization hs.ne_zero, Finsupp.prod, Nat.support_factorization]
  apply prod_congr rfl
  intro p hp
  rw [← Nat.support_factorization] at hp
  have hi := hs.natFactorization_le_one p
  have hn := Finsupp.mem_support_iff.mp hp
  simp [show n.factorization p = 1 by omega]

theorem eraseD_prod {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hP : ∀ p : ℕ, p.Prime → p ≤ X → p.Coprime W → p ∈ P)
    (hp : ∀ p ∈ P, Nat.Prime p) (hd : ∀ i, d i ∈ support W X) :
    (∏ p ∈ P \ D, (1 / ((p:ℝ)-1)) ^ (univ.filter fun i => p ∣ d i).card) =
    ∏ i, ((eraseD D (d i)).totient : ℝ)⁻¹ := by
  calc
    _ = ∏ p ∈ P \ D, ∏ i, if p ∣ d i then ((p:ℝ)-1)⁻¹ else 1 := by
      apply prod_congr rfl
      intro p _
      rw [one_div,← prod_filter,prod_const]
    _ = _ := by
      rw [prod_comm]
      apply prod_congr rfl
      intro i _
      have sq := (mem_filter.mp (eraseD_mem D (hd i))).2.1
      rw [totSF sq,
        Nat.cast_prod,← prod_inv_distrib,eraseD_filter P D hP hp (hd i),← prod_filter]
      apply prod_congr rfl
      intro p h
      rw [Nat.cast_sub (hp p (mem_sdiff.mp (mem_filter.mp h).1).1).one_le,Nat.cast_one]

#print axioms eraseD_prod
end Gaps.Sieve
