import Mathlib
open MeasureTheory
namespace SymPrime
noncomputable section
open scoped Classical

abbrev Ω := ℤ → ℝ

def shift (n : ℤ) (ω : Ω) : Ω := fun j => ω (j+n) - ω n + ω 0

def p (k : ℕ) := Nat.nth Nat.Prime (k-1)

def Bohr (R : Set ℕ) : Prop :=
  ∃ (m : ℕ) (l : Fin m → AddCircle (1:ℝ)) (U : Set (Fin m → AddCircle (1:ℝ))),
    IsOpen U ∧ 0 ∈ U ∧ ∀ i : ℕ, i ∈ R ↔ 0 < i ∧ i • l ∈ U

def bad (R : Set ℕ) (σ B : ℝ) (ω : Ω) : Prop :=
  ∀ N : ℕ, (∑ i ∈ (Finset.Icc 1 N).filter (fun i => i ∈ R ∧ 0 < σ * (ω (i:ℤ) + ω (-(i:ℤ)))), (i:ℝ)⁻¹) ≤ B

def near (D r q M s : ℕ) (ω : Ω) : Prop :=
  ∃ (h : ℕ) (j : Fin r → ℕ) (v : ℝ), 0 < h ∧ StrictMono j ∧
    (∀ i, 0 < j i ∧ j i < q) ∧ 0 ≤ v ∧ v ≤ M * (2:ℝ)^(s*D) ∧
    ∀ i, |ω (↑(j i * h)) - j i * v| < ((2:ℝ)⁻¹)^s

end
end SymPrime
