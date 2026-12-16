import Q473Plus.Surface.AdelicDualIndex
namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Filter Topology
open scoped Polynomial
noncomputable section
open Classical

def sextic (a : Fin 6 → ℤ) : Polynomial ℚ :=
  Polynomial.X^6 + ∑ i : Fin 6, Polynomial.C (a i : ℚ) * Polynomial.X^i.val

def sexticBox (B : ℕ) : Finset (Fin 6 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 6 => Finset.Icc (-(B : ℤ)) (B : ℤ)).filter
    (fun a => Squarefree (sextic a))

def indexedSextic (J : Polynomial ℚ → AbelianVariety ℚ → Prop) (a : Fin 6 → ℤ) : Prop :=
  ∃ A : AbelianVariety ℚ, J (sextic a) A ∧ A.dim = 2 ∧
    ∃ (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
      (polar : ∀ (l : ℕ) [Fact l.Prime],
        (LayerCoordinates.representation (Gal ℚ) (C l)).range ≤ standardFour ℤ_[l]),
      (fourRepresentation A C polar).range.index = 2

/-- LSTX, arXiv 1705.08777v3, Theorem 1.2, i=g=2 over Q,
with the S6 identification on p.6. J denotes the Jacobian relation
for the smooth projective model of y²=f(x), carried through the conclusion. -/
def sexticDensity (J : Polynomial ℚ → AbelianVariety ℚ → Prop) : Prop :=
  Tendsto (fun B : ℕ =>
    (((sexticBox B).filter (indexedSextic J)).card : ℝ) / (sexticBox B).card) atTop (𝓝 1)

theorem sextic_exists {J : Polynomial ℚ → AbelianVariety ℚ → Prop} (d : sexticDensity J) :
    ∃ a, Squarefree (sextic a) ∧ indexedSextic J a := by
  unfold sexticDensity at d
  obtain ⟨B,hB⟩ := (d.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).exists
  have pos : 0 < ((sexticBox B).filter (indexedSextic J)).card := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    simp [hz] at hB
  obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
  obtain ⟨hb,hi⟩ := Finset.mem_filter.mp ha
  exact ⟨a,(Finset.mem_filter.mp hb).2,hi⟩

theorem one_sextic {J : Polynomial ℚ → AbelianVariety ℚ → Prop} (d : sexticDensity J)
    (analytic : GeometricUniformisation)
    (ref : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → FreeLieReferences p) :
    ∃ a, Squarefree (sextic a) ∧ ∃ A : AbelianVariety ℚ, J (sextic a) A ∧ A.dim = 2 ∧
    Nonempty (↥(geometricEndRing A) ≃+* ℤ) ∧
    ∀ {I : Type} [Fintype I] (q b L : I → ℕ), (∀ i, 2 ≤ q i) →
    ∃ p : I → ℕ, Function.Injective p ∧ (∀ i, selectedPrime (q i) (p i)) ∧
      ∃ bound : ℕ, ∀ r : I → ℕ, (∀ i, bound ≤ r i) → ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ),
        FiniteDimensional ℚ E ∧ ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ h : ℕ, Nat.card (torsionOver B.variety (solvableLayer ↥E h)) =
            ∏ i, (p i)^(4*r i*2^h-6*L i+(if h ≡ b i [MOD q i] then L i else 0)) := by
  obtain ⟨a,ha,A,hA,dim,C,polar,image⟩ := sextic_exists d
  exact ⟨a,ha,A,hA,dim,fixed_four_periods A C polar analytic ref dim image⟩
end
end Q473Plus.Surface
