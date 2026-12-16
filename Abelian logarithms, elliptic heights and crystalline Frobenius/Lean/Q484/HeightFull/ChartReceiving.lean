import Q484.HeightFull.ChartWords

namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.Tensor Q484.Division NumberField IsDedekindDomain MvPolynomial
noncomputable section
variable {I J F V X Y Base : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

/-- The degree and local-pair outputs of a chart at the chosen letters suffice
for the receiving part of a batch. The non-scalar jet coefficients are free
to be chosen before the scalar correction. -/
theorem chart_receiving_words (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (x : MarkParam I J → ℚ_[p]) (u : V → MarkParam I J)
    (D : Ideal (𝓞 F) → X → Y → MvPolynomial V F)
    (A : Matrix X Y F) (S : ℝ)
    (deg : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j, ((D v i j).totalDegree : ℝ) ≤ S)
    (B δ : ↥(primesOverFinset place (𝓞 F)) → ℝ)
    (pair : ∀ v i j, localPair (B v) (δ v)
      (algebraMap F (receiveField F p place v) (A i j))
      (eval ((algebraMap ℚ_[p] (receiveField F p place v) ∘ x) ∘ u)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (D v.val i j))))
    (T : Ideal (𝓞 F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (ht : ∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (T v i j w).totalDegree ≤ ⌈S⌉₊) :
    let P := fun v i j => chartWords r u (D v i j) (T v i j)
    let b := ⌈S⌉₊
    let d := b + fixedDegree row col r f a
    b + fixedDegree row col r f a ≤ d ∧
    (∀ v ∈ primesOverFinset place (𝓞 F), ∀ i j w, (P v i j w).totalDegree ≤ b) ∧
    (∀ v i j, ‖algebraMap F (receiveField F p place v) (A i j)‖ ≤ B v) ∧
    ∃ original : ∀ v, X → Y → Word I J r → receiveField F p place v,
      (∀ v i j, algebraMap F (receiveField F p place v) (A i j) = ∑ w,
        original v i j w * pureCoordinates (2*r) (direction I J (receiveField F p place v)) w) ∧
      ∀ v i j w, ‖original v i j w - eval (algebraMap ℚ_[p] (receiveField F p place v) ∘ x)
        (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))‖ ≤ δ v := by
  intro P b d
  refine ⟨le_rfl,?_,fun v i j => (pair v i j).1,?_⟩
  · intro v hv i j w
    have h := (deg v hv i j).trans (Nat.le_ceil S)
    exact chartWords_degree r u _ _ (by exact_mod_cast h) (ht v hv i j) w
  let raw := fun (v : ↥(primesOverFinset place (𝓞 F))) i j w =>
    eval (algebraMap ℚ_[p] (receiveField F p place v) ∘ x)
      (MvPolynomial.map (algebraMap F (receiveField F p place v)) (P v.val i j w))
  refine ⟨fun v i j => absorbScalar r (algebraMap F (receiveField F p place v) (A i j))
    (raw v i j),fun v i j => absorbScalar_eq r _ _,?_⟩
  intro v i j w
  have h := (pair v i j).2.2
  rw [chartWords_eval r _ _ u _ (T v.val i j)] at h
  apply absorbScalar_error r _ (raw v i j) (receive_ultra F p place v) h
  change ‖raw v i j w - raw v i j w‖ ≤ _
  rw [sub_self,norm_zero]
  exact (norm_nonneg _).trans h

end
end Q484.HeightGrid
