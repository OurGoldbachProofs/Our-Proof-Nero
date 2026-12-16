import Q484.Criterion.BuildTrace

namespace Q484.JointCrystal
open Q484.Criterion Q484.Spectral NumberField
noncomputable section

variable {K E I : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Residues (receiving : Prop) (F J : Type)
    [Field F] [NumberField F] (q : ℕ) (R : Ideal (RingOfIntegers F) → Subring F) where
  L : Type
  s : Finset (Ideal (RingOfIntegers F))
  samples : Ideal (RingOfIntegers F) → Finset L
  ξ : F
  A : J → F
  lift : Ideal (RingOfIntegers F) → L → F
  T : Ideal (RingOfIntegers F) → L → J → F
  c : Ideal (RingOfIntegers F) → L → F
  D : ∀ M : Ideal (RingOfIntegers F),
      Ideal (RingOfIntegers F) → L → Submodule (R M) F
  hden : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, ∀ i ∈ samples v,
      ∀ d ∈ D M v i, ∀ j, d * T v i j ∈ R M
  hzero : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ v ∈ s, v ≠ M → ∀ i ∈ samples v,
      localMultiple (2 ^ q) (D M v i : Set F) (lift v i)
  hcong : ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ i ∈ samples M,
      localMultiple (2 ^ q) (D M M i : Set F) (ξ * c M i - lift M i)
  hres : receiving → ∀ M : Ideal (RingOfIntegers F), M ∈ s → M.IsMaximal → ∀ j,
      localMultiple (2 ^ q) (R M : Set F)
        (ξ * (A j - ∑ i ∈ samples M, c M i * T M i j))
  hξ : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → localMultiple (2 ^ q) (R M : Set F) ξ
  hA : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → M ∉ s → ∀ j, A j ∈ R M

/-- All coefficients and the two errors are fixed before imposing a zero.
At the receiving place only the indicated tensor equality is used. -/
structure Arithmetic (W : Submodule ℂ E) (Φ : E →L[ℂ] ℂ)
    (Z : I → E) (m : ℕ) (receiving : Prop) where
  F : Type
  J : Type
  A : Type
  [fieldF : Field F]
  [numberF : NumberField F]
  [finiteJ : Fintype J]
  Y : J → ℝ
  j : J
  hj : Y j = 1
  hy : 1 ≤ frob Y
  q : ℕ
  hm : 0 < (m : ℝ)
  hq : 0 < q
  R : Ideal (RingOfIntegers F) → Subring F
  frac : ∀ M : Ideal (RingOfIntegers F), M.IsMaximal → ∀ r ∈ R M,
    ∃ b : RingOfIntegers F, b ∉ M ∧ ∃ y : RingOfIntegers F,
      algebraMap (RingOfIntegers F) F b * r = algebraMap (RingOfIntegers F) F y
  localInput : Residues receiving F J q R
  support : J → Finset ℤ
  digits : J → ℤ → ℤ
  P : (J → ℝ) → ℝ
  diam : ℝ
  delta : ℝ
  cmp : twoErrorAt Y P diam delta
  s : Finset A
  cost : A → ℝ
  u : A → ℝ
  len : A → ℝ
  C : ℝ
  H : ℝ
  γ : ℝ
  ε : ℝ
  scale : ℝ
  data : ℝ
  ideal : ℝ
  δ : ℝ
  hstep : ∀ i ∈ s, cost i ≤ u i * C + len i * H + len i * ε
  hu : ∑ i ∈ s, u i = 1
  hlen : ∑ i ∈ s, len i = 1 + 2 * γ
  hγ : 0 ≤ γ
  hdim : C + H ≤ scale + data + ε
  hgap : 1 ≤ scale - 2 * H
  hideal : (1 + γ) * scale + data - δ ≤ ideal
  hslack : ε + (1 + 2 * γ) * ε + δ ≤ γ / 2
  t : ℝ
  overhead : ℝ
  tol : ℝ
  Dhalf : ℝ
  ht : 0 ≤ t
  hD : 0 < Dhalf
  hq' : m * Dhalf ≤ q
  hY : P Y = t * ideal
  models : W ⊓ LinearMap.ker Φ.toLinearMap < W →
    ∀ y : I → E, (∀ i, y i ∈ W) → (∀ i, Φ (y i) = 0) →
    (∀ i, ‖Z i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹) →
    let r := fun i => dyadicTrunc (support i) (digits i) m
    Nonempty (ModelData J r (P r) (t * ∑ i ∈ s, cost i) overhead)
  herr : frob (Y - (fun i => dyadicTrunc (support i) (digits i) m) -
    fun i => (Algebra.trace ℚ F (rawTraceArray localInput.s localInput.samples localInput.ξ localInput.A localInput.lift localInput.T i) : ℝ)) ≤ tol
  htol : tol < 1
  hsmall : (3 / Real.log 2) * tol + Dhalf⁻¹ < 1
  size : 0 ≤ t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)
  small : ((3 / Real.log 2) * tol + Dhalf⁻¹) *
    (t * ideal + diam * (Real.log (Fintype.card J) / Real.log 2)) ≤ 1
  budget : 1 + delta * (Real.log 3 / Real.log 2) + overhead < t * γ / 2

def Arithmetic.trace {W : Submodule ℂ E} {Φ : E →L[ℂ] ℂ} {Z : I → E}
    {m : ℕ} {receiving : Prop} (A : Arithmetic W Φ Z m receiving)
    (f : I → ℂ) (b : I) (hb : Z b = 0) (fp : K)
    (h : fp = 0 → receiving) (hz : fp = 0) :
    TraceData fp W Φ (fun _ => 1) f Z b ((2:ℝ)^(m^4))⁻¹ := by
  letI := A.fieldF
  letI := A.numberF
  letI := A.finiteJ
  let L := A.localInput
  let B : LocalData fp A.F A.J A.q A.R :=
    ⟨L.L,L.s,L.samples,L.ξ,L.A,L.lift,L.T,L.c,L.D,L.hden,L.hzero,L.hcong,
      fun he => L.hres (h he),L.hξ,L.hA⟩
  refine buildTrace hz W Φ (fun _ => 1) f Z b _ A.Y A.j A.hj A.hy m A.q A.hm A.hq
    A.R A.frac B A.support A.digits _ rfl A.P A.diam A.delta A.cmp
    A.s A.cost A.u A.len A.C A.H A.γ A.ε A.scale A.data A.ideal A.δ
    A.hstep A.hu A.hlen A.hγ A.hdim A.hgap A.hideal A.hslack A.t A.overhead A.tol
    A.Dhalf A.ht A.hD A.hq' A.hY ?_ A.herr A.htol A.hsmall A.size A.small A.budget
  intro hlt y hy hk hc
  exact A.models hlt y hy hk (fun i => by simpa [transformedSample,hb] using hc i)

end
end Q484.JointCrystal
