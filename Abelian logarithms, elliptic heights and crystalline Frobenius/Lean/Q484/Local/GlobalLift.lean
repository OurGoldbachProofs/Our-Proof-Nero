import Q484.Local.LiftRadius
import Q484.Local.LiftDenominator

namespace Q484.Local

variable {K : Type*} [Field K] [NumberField K]

/-- §3.4, lines 1004–1012. The receiving fields F v are to be completions
at places above p, with normalized weights w v. The parameter disc is
log([K:ℚ] rd(K)) in natural logarithms. FW Lemma 5.2 is used only for one
integral target in one completion, radius |p^u|, unit balls at all other
finite places, and the same radius exp R at every infinite place.
The latter weights total one. The target is integral and the ball is
contained in the valuation ring, hence the approximant is integral. -/
theorem global_scaled_lift {V I : Type*} (H : V → Type*)
    [∀ v, Fintype (H v)] (F : V → Type*) [∀ v, NormedField (F v)]
    [∀ v, Algebra K (F v)] (p e u : ℕ) (hp : 0 < p)
    (w : V → ℝ) (hw : ∀ v, w v ≤ 1) (disc : ℝ)
    (hn : ∀ v, ‖(p : F v)‖ = (p : ℝ)⁻¹)
    (fw : ∀ (v : V) (z : F v), ‖z‖ ≤ 1 → ∀ R : ℝ,
      disc ≤ R + w v * (-Real.log ((p : ℝ) ^ u)) →
      ∃ x : K, IsIntegral ℤ x ∧ ‖algebraMap K (F v) x - z‖ ≤ ‖(p : F v) ^ u‖ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp R)
    (A : ∀ v, Matrix I (H v) (F v)) (B : ∀ v, Matrix (H v) I (F v))
    (ha : ∀ v i k, ‖(p : F v) ^ e * A v i k‖ ≤ 1)
    (hb : ∀ v k j, ‖(p : F v) ^ e * B v k j‖ ≤ 1) :
    ∃ (L : ∀ v, Matrix I (H v) K) (M : ∀ v, Matrix (H v) I K),
      (∀ v i k, IsIntegral ℤ (L v i k) ∧
        ‖algebraMap K (F v) (L v i k) - (p : F v) ^ e * A v i k‖ ≤ ((p : ℝ) ^ u)⁻¹ ∧
        ∀ σ : K →+* ℂ, ‖σ (L v i k)‖ ≤ Real.exp disc * (p : ℝ) ^ u) ∧
      (∀ v k j, IsIntegral ℤ (M v k j) ∧
        ‖algebraMap K (F v) (M v k j) - (p : F v) ^ e * B v k j‖ ≤ ((p : ℝ) ^ u)⁻¹ ∧
        ∀ σ : K →+* ℂ, ‖σ (M v k j)‖ ≤ Real.exp disc * (p : ℝ) ^ u) ∧
      ∀ v i j, IsIntegral ℤ ((p : K) ^ (2 * e) *
        (∑ k, L v i k / (p : K) ^ e * (M v k j / (p : K) ^ e))) := by
  classical
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp
  have hc : 0 ≤ Real.log ((p : ℝ) ^ u) :=
    Real.log_nonneg (one_le_pow₀ (by exact_mod_cast (show 1 ≤ p from hp)))
  have single (v : V) (z : F v) (hz : ‖z‖ ≤ 1) :
      ∃ x : K, IsIntegral ℤ x ∧ ‖algebraMap K (F v) x - z‖ ≤ ((p : ℝ) ^ u)⁻¹ ∧
        ∀ σ : K →+* ℂ, ‖σ x‖ ≤ Real.exp disc * (p : ℝ) ^ u := by
    have budget := lift_radius_budget ({true} : Finset Bool)
      (fun b => if b then 1 else w v) (by simp) false (by simpa using hw v)
      disc _ hc
    rw [Finset.sum_singleton] at budget
    change disc ≤ 1 * (disc + Real.log ((p : ℝ) ^ u)) +
      w v * (-Real.log ((p : ℝ) ^ u)) at budget
    rw [one_mul] at budget
    obtain ⟨x, hx, hclose, hinf⟩ := fw v z hz _ budget
    rw [norm_pow, hn, inv_pow] at hclose
    refine ⟨x, hx, hclose, fun σ => ?_⟩
    simpa only [Real.exp_add, Real.exp_log (pow_pos hpos u)] using hinf σ
  let T := Σ v : V, (I × H v) ⊕ (H v × I)
  let target : (t : T) → F t.1 := fun t =>
    Sum.elim (fun a => (p : F t.1) ^ e * A t.1 a.1 a.2)
      (fun b => (p : F t.1) ^ e * B t.1 b.1 b.2) t.2
  have ht (t : T) : ‖target t‖ ≤ 1 := by
    rcases t with ⟨v, a | b⟩
    · exact ha v a.1 a.2
    · exact hb v b.1 b.2
  choose x hx using fun t : T => single t.1 (target t) (ht t)
  let L : ∀ v, Matrix I (H v) K := fun v => Matrix.of fun i k => x ⟨v, .inl (i, k)⟩
  let M : ∀ v, Matrix (H v) I K := fun v => Matrix.of fun k j => x ⟨v, .inr (k, j)⟩
  exact ⟨L, M, fun v i k => hx ⟨v, .inl (i, k)⟩, fun v k j => hx ⟨v, .inr (k, j)⟩,
    lift_common_denominator p e hp L M (fun v i k => (hx ⟨v, .inl (i, k)⟩).1)
      (fun v k j => (hx ⟨v, .inr (k, j)⟩).1)⟩

end Q484.Local
