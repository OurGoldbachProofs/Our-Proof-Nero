import Mathlib

namespace Q473Plus.Lie.Greenberg

variable {X R : Type*} [CommRing R] [IsDomain R]

def Lifts (p : R) (near : ℕ → X → X → Prop) (F : Set (X → R)) (A : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x, (∀ f ∈ F, p^(A*n) ∣ f x) →
    ∃ y, near n x y ∧ ∀ f ∈ F, f y = 0

theorem jacobian (p : R) (near : ℕ → X → X → Prop)
    (weaken : ∀ {n m x y}, n ≤ m → near m x y → near n x y)
    (F G : Set (X → R)) (sub : G ⊆ F) (q J : X → R)
    (preserve : ∀ n x y, near n x y → p^n ∣ q x - q y)
    (kill : ∀ y, (∀ g ∈ G, g y = 0) → ∀ f ∈ F, q y * f y = 0)
    (hensel : ∀ (k n : ℕ) (x : X), 2*n ≤ k → (¬ p^n ∣ J x) →
      (∀ g ∈ G, p^k ∣ g x) → ∃ y, near (k-n) x y ∧ ∀ g ∈ G, g y = 0)
    {A : ℕ} (lower : Lifts p near (insert (fun x => q x * J x) F) A) :
    Lifts p near F (2*A+2) := by
  intro n hn x hx
  have eq : (2*A+2)*n = 2*(A*n)+2*n := by ring
  by_cases hq : p^(A*n) ∣ q x * J x
  · obtain ⟨y,hy,hy'⟩ := lower n hn x (by
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | hf
      · exact hq
      · exact (pow_dvd_pow p (show A*n ≤ (2*A+2)*n by omega)).trans (hx f hf))
    exact ⟨y, hy, fun f hf => hy' f (Set.mem_insert_of_mem _ hf)⟩
  · have hJ : ¬ p^(A*n) ∣ J x := fun h => hq (dvd_mul_of_dvd_right h _)
    obtain ⟨y, hy, hy'⟩ := hensel ((2*A+2)*n) (A*n) x (by omega) hJ
      (fun g hg => hx g (sub hg))
    have hne : q y ≠ 0 := by
      intro hz
      have h := preserve (A*n) x y (weaken (by omega) hy)
      rw [hz, sub_zero] at h
      exact hq (dvd_mul_of_dvd_left h _)
    exact ⟨y, weaken (by omega) hy, fun f hf => (mul_eq_zero.mp (kill y hy' f hf)).resolve_left hne⟩

end Q473Plus.Lie.Greenberg
