import Q473Plus.Exact.ProjectedLists
namespace Q473Plus.Exact
open Finset
variable {p : ℕ} [Fact p.Prime]

inductive ExpWord
  | letter (a : DynkinLetter)
  | mul (left right : ExpWord)

noncomputable def ExpWord.series (p : ℕ) [Fact p.Prime] {A : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] (x y : A) : ExpWord → ℕ → A
  | .letter a => expCoeffs p (a.eval x y)
  | .mul a b => orderedConvolution (a.series p x y) (b.series p x y)

def ExpWord.pair := mul (.letter .first) (.letter .second)
def ExpWord.commutator := mul (mul pair (.letter .negFirst)) (.letter .negSecond)

def ExpWord.universal (p : ℕ) [Fact p.Prime] (a : ExpWord) (k n : ℕ)
    (w : List (BlockWord n)) : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℚ_[p] A] (x y : A),
    logPower (a.series p x y) k n = (w.map (BlockWord.eval p x y)).sum

theorem universal_transport {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A]
    {D : Type} [NormedRing D] [NormedAlgebra ℚ_[p] D]
    (f : A →ₐ[ℚ_[p]] D) (x y : A) (w : ExpWord) (n : ℕ) :
    f (w.series p x y n) = w.series p (f x) (f y) n := by
  induction w generalizing n with
  | letter a =>
    cases a <;> simp [ExpWord.series,expCoeffs,DynkinLetter.eval,map_smul]
  | mul a b ha hb =>
    simp only [ExpWord.series,orderedConvolution,map_sum,map_mul,ha,hb]
end Q473Plus.Exact
