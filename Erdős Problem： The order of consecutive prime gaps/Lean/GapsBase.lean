import Mathlib
open Filter
namespace Gaps
noncomputable section
variable {K k : ℕ}

def selected (H : Fin K → ℕ) (n : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun i => Nat.Prime (n + H i)

@[simp] theorem mem_selected {H : Fin K → ℕ} {n : ℕ} {i : Fin K} :
    i ∈ selected H n ↔ Nat.Prime (n + H i) := by simp [selected]

def Admissible (H : Fin K → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ b : ℕ, ∀ i, ¬ p ∣ b + H i

def Clean (H : Fin K → ℕ) (n : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ Finset.univ.sup H → Nat.Prime (n+t) → ∃ i, H i = t

def HasOrder (d : Fin k → ℕ) (π : Equiv.Perm (Fin k)) : Prop :=
  ∀ i j, d i < d j ↔ π i < π j

def Separated (R : ℝ) (d : Fin k → ℕ) : Prop :=
  ∀ i j, i ≠ j → (d i : ℝ) * R < d j ∨ (d j : ℝ) * R < d i

def Realizes (p : ℕ) (d : Fin k → ℕ) : Prop :=
  ∃ P : Fin (k+1) → ℕ, P 0 = p ∧ StrictMono P ∧ (∀ i, Nat.Prime (P i)) ∧
    (∀ i : Fin k, P i.succ - P i.castSucc = d i) ∧
    ∀ i : Fin k, ∀ t : ℕ, P i.castSucc < t → t < P i.succ → ¬ t.Prime

def Recurs (d : Fin k → ℕ) : Prop := ∀ B : ℕ, ∃ p, B ≤ p ∧ Realizes p d
def Fixed (k : ℕ) (π : Equiv.Perm (Fin k)) := ∃ d, HasOrder d π ∧ Recurs d
def FixedSep (R : ℝ) (π : Equiv.Perm (Fin k)) := ∃ d, HasOrder d π ∧ Separated R d ∧ Recurs d
def Ffix (k : ℕ) := Nat.card {π // Fixed k π}
def Recurring (π : Equiv.Perm (Fin k)) := ∀ B : ℕ, ∃ p, B ≤ p ∧ ∃ d, HasOrder d π ∧ Realizes p d
def F (k : ℕ) := Nat.card {π // @Recurring k π}

structure Moments (m N : ℕ) (H : Fin K → ℕ) (w : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ w n
  norm : ∑ n ∈ Finset.Ioc N (2*N), w n = 1
  mean : (5/2 : ℝ)*m ≤ ∑ n ∈ Finset.Ioc N (2*N), w n * (selected H n).card
  pair : ∀ i j, i ≠ j → (∑ n ∈ Finset.Ioc N (2*N),
    if i ∈ selected H n ∧ j ∈ selected H n then w n else 0) ≤ 256*((m : ℝ)/K)^2

def FixedMoments (m K : ℕ) := ∀ H : Fin K → ℕ, StrictMono H → Admissible H →
  ∀ᶠ N : ℕ in atTop, ∃ w, Moments m N H w ∧
    ∀ n ∈ Finset.Ioc N (2*N), 0 < w n → Clean H n
end
end Gaps
