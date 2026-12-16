import Q473Plus.Exact.AssociativeWords
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem word_sum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → A → A → A)
    (h : ∀ i ∈ s, wordSum p n (f i)) : wordSum p n (fun x y => ∑ i ∈ s, f i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (word_zero (p := p) (A := A) n)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact word_add (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem word_convolution {f g : A → A → ℕ → A}
    (hf : ∀ n, wordSum p n (fun x y => f x y n))
    (hg : ∀ n, wordSum p n (fun x y => g x y n)) (n : ℕ) :
    wordSum p n (fun x y => orderedConvolution (f x y) (g x y) n) := by
  apply word_sum (antidiagonal n) n (fun ij x y => f x y ij.1 * g x y ij.2)
  intro ij hij
  rw [← mem_antidiagonal.mp hij]
  exact word_mul (hf _) (hg _)

theorem word_product (n : ℕ) : wordSum p n (fun x y : A =>
    orderedConvolution (expCoeffs p x) (expCoeffs p y) n) :=
  word_convolution (fun k => word_exp .first k) (fun k => word_exp .second k) n

theorem word_commutator (n : ℕ) : wordSum p n (fun x y : A =>
    orderedConvolution (orderedConvolution (orderedConvolution (expCoeffs p x) (expCoeffs p y))
      (expCoeffs p (-x))) (expCoeffs p (-y)) n) :=
  word_convolution (word_convolution (fun k => word_product k) (fun k => word_exp .negFirst k))
    (fun k => word_exp .negSecond k) n
end Q473Plus.Exact
