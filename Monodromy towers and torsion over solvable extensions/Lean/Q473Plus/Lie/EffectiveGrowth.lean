import Q473Plus.Lie.EffectiveTriple
import Q473Plus.Lie.NormGrowth
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple

theorem effective_growth {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    {r : ℕ} (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (a : Formula ℤ σ) (F : List (Formula ℤ σ))
    (h : (bracketTensor b f).generic a F)
    {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra ℤ_[p] E]
    [FaithfulSMul ℤ_[p] E] [Algebra ℚ_[p] E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ_[p] E]
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t : ℕ)
    (ha : ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id a))
    (hF : ∀ z ∈ F, ev (poly id z) = 0)
    {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [IsUltrametricDist (Coords (Fin r → K))]
    (i : integralClosure ℤ_[p] E →+* K) (ball : ∀ z, ‖i z‖ ≤ 1)
    (hp : (p : K) ≠ 0) (hlt : ‖(p : K)‖ < 1)
    (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
    (hb : ∀ v w k, B v w k = ∑ j, ∑ l,
      i (algebraMap ℤ_[p] (integralClosure ℤ_[p] E) (ev (poly id (b k j l)))) * v j * w l)
    (bound : ∀ x y, ‖B x y‖ ≤ ‖x‖ * ‖y‖)
    (jac : ∀ x y z, B x (B y z) + B y (B z x) + B z (B x y) = 0)
    (skew : ∀ x y, B x y = - B y x) (alt : ∀ x, B x x = 0)
    (cont : Continuous (Triple.residual B))
    (φ : (Fin r → K) →ₗ[K] K) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖)
    (hf : ∀ z, φ z = ∑ j, i (algebraMap ℤ_[p] (integralClosure ℤ_[p] E)
      (ev (poly id (f j)))) * z j) 
    {R : Type} [CommRing R] [Module R (Fin r → K)]
    (A : (Fin r → K) →ₗ[R] (Fin r → K) →ₗ[R] (Fin r → K))
    (agree : ∀ x y, A x y = B x y)
    (L : Submodule R (Fin r → K)) (mem : ∀ z, ‖z‖ ≤ 1 → z ∈ L)
    (π d : R) (hd : d * 2 = π) (compat : ∀ z : Fin r → K, π • z = (p : K) • z)
    (m k : ℕ) (deep : ∀ z ∈ layer A L m, ‖φ z‖ ≤ ‖(p : K)‖^k) :
    k ≤ (2 * (bracketTensor b f).bound a F h + 1) * 2^m * (t+1) := by
  obtain ⟨s,_,hs,j,y,hy,hj,ef,he,fh⟩ := effective_triple b f a F h ev t ha hF i ball
    hp hlt B hb bound jac skew alt cont φ hφ hf
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff] at hy
  have det : ‖(p : K)‖^s ≤ ‖φ y.1‖ ∨ ‖(p : K)‖^s ≤ ‖φ y.2.1‖ ∨ ‖(p : K)‖^s ≤ ‖φ y.2.2‖ := by
    change ‖(p : K)‖^s ≤ ‖φ (component j y)‖ at hj
    fin_cases j
    · left
      simpa [show component (0:Fin 3) y = y.1 by ext; simp [component,pack3]] using hj
    · right; left
      simpa [show component (1:Fin 3) y = y.2.1 by ext; simp [component,pack3]] using hj
    · right; right
      simpa [show component (2:Fin 3) y = y.2.2 by ext; simp [component,pack3]] using hj
  have aux := norm_growth A B agree L mem π d hd (p : K) (norm_pos_iff.mpr hp) hlt compat
    φ y.1 y.2.1 y.2.2 ef he fh hy.1 hy.2.1 hy.2.2 det deep
  have ht := Nat.mul_le_mul_left (2^m) hs
  have hpos : 1 ≤ 2^m := Nat.one_le_pow m 2 (by decide)
  have hs' := Nat.mul_le_mul_right s hpos
  have ht' := Nat.zero_le (2^m * t)
  have eq := loss_exact s m
  nlinarith only [aux, ht, hs', ht', eq]

end Q473Plus.Lie.Grid
