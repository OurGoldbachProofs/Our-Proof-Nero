import SymBase
import SymSieveAssemble
open Finset Filter

namespace SymPrime.Sieve

theorem scaled_tuple_of_interval
    (sift_interval : ∀ (P A : Finset ℕ) (N X D : ℕ),
      (∀ p ∈ P, Nat.Prime p) → (∀ p ∈ P, (A.image (· % p)).card < p) →
      1 < D → (∑ p ∈ P, ((A.image (· % p)).card : ℝ) / p * Real.log p) ≤ Real.log D / 2 →
      (((Ioc N (N+X)).filter fun n => ∀ p ∈ P, ∀ a ∈ A, ¬ p ∣ n+a).card : ℝ) ≤
        2 * X * (∏ p ∈ P, (1 - ((A.image (· % p)).card : ℝ) / p)) + (D:ℝ)^8)
    (r : ℕ)
    (scale : ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ z X : ℕ, 2 ≤ z ∧ z ≤ N ∧
      (p (2*N) ≤ N+X) ∧ ((X:ℝ) * (1/Real.log z)^(r+1) ≤ K * N / (Real.log N)^r) ∧
      (((z^(4*(r+1)):ℕ):ℝ)^8 ≤ (N:ℝ)/(Real.log N)^r)) :
    ∃ K C : ℝ, 0<K ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop, ∃ X : ℕ, p (2*N) ≤ N+X ∧
      ∀ h : Fin r → ℕ, StrictMono (Fin.cons 0 h : Fin (r+1) → ℕ) →
      (((Ioc N (N+X)).filter fun n => ∀ i : Fin (r+1),
        Nat.Prime (n+(Fin.cons 0 h : Fin (r+1) → ℕ) i)).card : ℝ) ≤
        K * N / (Real.log N)^r * boxWeight C h := by
  obtain ⟨K,C,hK,hC,upper⟩ := tuple_bound_of_interval sift_interval r
  obtain ⟨B,hB,hs⟩ := scale
  refine ⟨K*B+1,C,by positivity,hC,?_⟩
  filter_upwards [hs] with N hn
  obtain ⟨z,X,hz,hzN,hp,hmain,herr⟩ := hn
  refine ⟨X,hp,?_⟩
  intro h hm
  have weight : 1 ≤ boxWeight C h := by
    unfold boxWeight collision
    have bound : ∀ {ι : Type} (s : Finset ι) (f : ι → ℝ),
        (∀ i ∈ s, 1 ≤ f i) → 1 ≤ ∏ i ∈ s, f i := by
      intro ι s f hf
      simpa using prod_le_prod₀ (s := s) (f := fun _ => (1:ℝ)) (g := f)
        (fun _ _ => zero_le_one) hf
    refine bound _ _ (fun i _ => bound _ _ (fun j _ => bound _ _ (fun p _ => ?_)))
    exact le_add_of_nonneg_right (by positivity)
  have w0 : 0 ≤ boxWeight C h := zero_le_one.trans weight
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have he : (z:ℝ)^(32*(r+1)) ≤ (N:ℝ)/(Real.log N)^r := by
    rw [Nat.cast_pow, ← pow_mul, show 4 * (r + 1) * 8 = 32 * (r + 1) by ring] at herr
    exact herr
  apply (upper h hm N X z hz hzN).trans
  rw [mul_assoc K (X:ℝ) ((1 / Real.log z)^(r+1))]
  apply (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmain hK.le) w0)
    (he.trans (le_mul_of_one_le_right (by positivity) weight))).trans_eq
  ring

#print axioms scaled_tuple_of_interval
end SymPrime.Sieve
