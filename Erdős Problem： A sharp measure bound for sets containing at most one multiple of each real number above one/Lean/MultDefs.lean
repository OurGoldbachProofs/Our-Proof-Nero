import Mathlib
open Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Multiples

def Admissible (S : Set ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ m n : ℕ, 0 < m → 0 < n → (m:ℝ)*x ∈ S → (n:ℝ)*x ∈ S → m = n

def Sharp (D : Set ℝ) (c : ℝ) : Prop :=
  IsGreatest {v : ℝ≥0∞ | ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ D ∧ Admissible S ∧ volume S = v}
    (ENNReal.ofReal c)

def interval (T : ℝ) := Ioo (20/3 : ℝ) (min T (27/4))
def baseSet : Set ℝ := Ioo (5/3) (9/4) ∪ Ioo (5/2) 3 ∪ Ioo (9/2) 5
def exchange (T : ℝ) : Set ℝ :=
  (baseSet \ (Ioo (20/3/4) (min T (27/4)/4) ∪ Ioo (20/3/3) (min T (27/4)/3) ∪
    Ioo (2*(20/3)/5) (2*min T (27/4)/5))) ∪ interval T
def firstExchange (T : ℝ) : Set ℝ :=
  (Ioo (3/2) 3 \ (Ioo (9/2/2) (T/2) ∪ Ioo (9/2/3) (T/3))) ∪ Ioo (9/2) T
def equalitySet : Set ℝ :=
  Ioc (5/3) (9/4) ∪ Ioc (5/2) (8/3) ∪ Ioc (27/10) 3 ∪ Ioc (9/2) 5 ∪ Ioc (20/3) 7

def cutoff (a b x : ℝ) : ℝ := if a < x ∧ x ≤ b then 1 else 0
def weight (T x : ℝ) : ℝ :=
  cutoff 1 2 x + 17/40 * cutoff 1 (5/3) x + 23/40 * cutoff 1 (3/2) x +
  1/20 * cutoff (9/4) (5/2) x + 1/12 * cutoff (20/3/5) (min T (27/4)/5) x
def smallWeight (x : ℝ) : ℝ := cutoff 1 2 x + cutoff 1 (3/2) x
def W (w : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ := ∑' m : ℕ, ENNReal.ofReal (w (y/m)/m)

end Multiples

