import SymSieveDef
import SymSieveEndpoints
open Finset Filter
open scoped Classical
namespace SymPrime.Sieve

theorem p_increases {k m : ℕ} (hk : 0 < k) (lt : k < m) : p k < p m :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega : k - 1 < m - 1)

theorem p_large (k : ℕ) : k < p k := by
  have bound (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n := by
    induction n with
    | zero => exact (Nat.prime_nth_prime _).two_le
    | succ n ih =>
      have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) := mono (Nat.lt_succ_self n)
      omega
  unfold p
  have := bound (k-1)
  omega

variable {r : ℕ}

private noncomputable def offsets (k : ℕ) (f : Fin r → ℕ) (i : Fin r) := p (k+f i) - p k

theorem sample_injection (x : Fin r → ℝ) (t : ℝ) (S : Finset (Fin r → ℕ))
    (good : ∀ f ∈ S, StrictMono f ∧ ∀ i, 0 < f i)
    {N X : ℕ} (hn : 1 < N) (hx : p (2*N) ≤ N+X) :
    (∑ k ∈ Ico N (2*N), ((S.filter (fun f => ∀ i, |sample N k (f i)-x i| < t)).card : ℝ))
    ≤ ∑ h ∈ (Fintype.piFinset (fun i => Ico (lo N (x i) t) (hi N (x i) t))).filter
      (fun h => StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ)),
      (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) := by
  let U := (Ico N (2*N)).sigma fun k =>
    S.filter (fun f => ∀ i, |sample N k (f i)-x i| < t)
  let V := ((Fintype.piFinset (fun i => Ico (lo N (x i) t) (hi N (x i) t))).filter
      (fun h => StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ))).sigma fun h =>
      (Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)
  suffices h : U.card ≤ V.card by
    simpa only [U,V,card_sigma,Nat.cast_sum] using (Nat.cast_le (α := ℝ)).mpr h
  refine card_le_card_of_injOn (fun a => ⟨offsets a.1 a.2,p a.1⟩) ?_ ?_
  · rintro ⟨k,f⟩ h
    obtain ⟨hk,hf⟩ := mem_sigma.mp h
    obtain ⟨lower,upper⟩ := mem_Ico.mp hk
    change N ≤ k at lower
    change k < 2*N at upper
    obtain ⟨sf,eq⟩ := mem_filter.mp hf
    obtain ⟨mono,pos⟩ := good f sf
    have hk0 : 0 < k := by omega
    have lt (i : Fin r) : p k < p (k+f i) :=
      p_increases hk0 (Nat.lt_add_of_pos_right (pos i))
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,?_⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_of_le_of_lt lower (p_large k),
        (p_increases hk0 upper).le.trans hx⟩,?_⟩⟩
    · intro i
      apply mem_box hn
      change |((p (k+f i) - p k : ℕ) : ℝ) / Real.log N - x i| < t
      rw [Nat.cast_sub (lt i).le]
      have he : |sample N k (f i) - x i| < t := eq i
      simpa only [sample, show ((k : ℤ) + (f i : ℤ)).toNat = k + f i by omega] using he
    · apply Fin.strictMono_cons.mpr
      refine ⟨fun i => Nat.sub_pos_of_lt (lt i),?_⟩
      intro i j ij
      have h := p_increases (by omega : 0 < k + f i) (Nat.add_lt_add_left (mono ij) k)
      change p (k+f i) - p k < p (k+f j) - p k
      have := lt i
      omega
    · intro i
      change Nat.Prime (p k + (Fin.cons 0 (offsets k f) : Fin (r+1) → ℕ) i)
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,add_zero]; exact Nat.prime_nth_prime _
      | succ i =>
        rw [Fin.cons_succ,offsets,Nat.add_sub_of_le (lt i).le]
        exact Nat.prime_nth_prime _
  · rintro ⟨k,f⟩ hk ⟨m,g⟩ hm h
    have kpos : 0 < k := lt_of_lt_of_le (by omega : 0 < N)
      (mem_Ico.mp (mem_sigma.mp hk).1).1
    have mpos : 0 < m := lt_of_lt_of_le (by omega : 0 < N)
      (mem_Ico.mp (mem_sigma.mp hm).1).1
    have he : p k = p m := eq_of_heq (Sigma.mk.inj h).2
    have km : k = m := by
      unfold p at he
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he
      omega
    subst m
    have off : offsets k f = offsets k g := (Sigma.mk.inj h).1
    have fg : f = g := by
      funext i
      have a := congrFun off i
      unfold offsets at a
      have pf := (good f (mem_filter.mp (mem_sigma.mp hk).2).1).2 i
      have pg := (good g (mem_filter.mp (mem_sigma.mp hm).2).1).2 i
      have f1 := p_increases kpos (Nat.lt_add_of_pos_right pf)
      have g1 := p_increases kpos (Nat.lt_add_of_pos_right pg)
      have e : p (k+f i) = p (k+g i) := by omega
      unfold p at e
      have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e
      omega
    rw [fg]
#print axioms sample_injection
end SymPrime.Sieve
