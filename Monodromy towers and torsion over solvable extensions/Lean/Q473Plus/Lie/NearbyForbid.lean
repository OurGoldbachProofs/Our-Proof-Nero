import Q473Plus.Lie.ComparisonExclude
import Q473Plus.Lie.BlockColumns
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
variable {p d : ℕ} [Fact p.Prime] {H : Type} [Group H]

structure SplitFrame {L : Type} [Field L] [Algebra ℚ_[p] L] (O : LocalIntegers p L)
    (S : Set (Mat d p)) (a : ℕ) where
  V : Type
  [ring : CommRing V]
  [dom : IsDomain V]
  [vr : ValuationRing V]
  F : Type
  [field : Field F]
  [base : Algebra V F]
  [frac : IsFractionRing V F]
  φ : O.V →+* V
  hp : (p : V) ≠ 0
  nonunit : ¬ IsUnit (p : V)
  δ : V
  div : δ^2 ∣ (p : V)^a
  P : Matrix (Fin d) (Fin d) F
  Q : Matrix (Fin d) (Fin d) F
  integral : ∀ i k, IsLocalization.IsInteger V (P i k)
  denominator : ∀ i k, IsLocalization.IsInteger V (algebraMap V F δ * Q i k)
  inv : Q * P = 1
  rep : CommonRepeated (fun X : S =>
    P * (X.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) * Q)

theorem nearby_forbid (π : (Mat d p)ˣ →* H) (U D : Subgroup (Mat d p)ˣ)
    (S : Set (Mat d p)) (a b n : ℕ) (hn : a+b < n)
    (red : ∀ g h : (Mat d p)ˣ, π g = π h → ∀ i k, (p : ℤ_[p])^n ∣ g.val i k - h.val i k)
    (sand : ∀ r, 1 ≤ r → r ≤ d → Sandwich S U (p : ℤ_[p]) n b r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ d →
      ∀ O : LocalIntegers p L, Nonempty (SplitFrame O S a)) :
    ∀ W : Subgroup (Mat d p)ˣ, W ≤ D → W.map π = U.map π →
      ∀ x : Fin d → AlgebraicClosure ℚ_[p], x ≠ 0 →
        ¬ ∀ g ∈ W, ∃ z : AlgebraicClosure ℚ_[p], (g : Mat d p).map
          ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x := by
  intro W _ same x hx he
  obtain ⟨L,hL,hd,O,u,hu,hg⟩ := weight_integral W x hx he integers
  obtain ⟨s⟩ := frame L hL hd O
  letI := s.ring
  letI := s.dom
  letI := s.vr
  letI := s.field
  letI := s.base
  letI := s.frac
  letI := hL
  obtain ⟨P,Q,inv,rep⟩ := block_columns (s.φ.comp (algebraMap ℤ_[p] O.V))
    (fun k => s.φ (O.basis k)) S s.δ s.P s.Q s.integral s.denominator s.inv s.rep
  exact comparison_exclude π U W same S a b n hn red O
    (sand _ (Module.finrank_pos (R := ℚ_[p]) (M := L)) hd) u hu hg s.φ s.hp s.nonunit
    s.δ s.div P Q inv rep
end Q473Plus.Lie.Nearby
