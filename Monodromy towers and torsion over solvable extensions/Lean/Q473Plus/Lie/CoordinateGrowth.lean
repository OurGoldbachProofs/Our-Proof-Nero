import Q473Plus.Lie.WordGeneric
import Q473Plus.Lie.CoordinateLayer
import Q473Plus.Lie.IntegralHalf
import Q473Plus.Lie.Contractive
import Q473Plus.Lie.CompleteEmbedding
import Q473Plus.Lie.EffectiveGrowth
namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas Triple

private theorem prod_ultra {V W : Type} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [IsUltrametricDist V] [IsUltrametricDist W] : IsUltrametricDist (V × W) := by
  constructor
  intro x y z
  simp only [Prod.dist_eq]
  exact max_le ((IsUltrametricDist.dist_triangle_max x.1 y.1 z.1).trans
      (max_le_max (le_max_left _ _) (le_max_left _ _)))
    ((IsUltrametricDist.dist_triangle_max x.2 y.2 z.2).trans
      (max_le_max (le_max_right _ _) (le_max_right _ _)))

private theorem pi_ultra {r : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K] :
    IsUltrametricDist (Fin r → K) := by
  constructor
  intro x y z
  simp only [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [show (x-z) i = (x-y) i + (y-z) i by simp]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le_max (norm_le_pi_norm _ i) (norm_le_pi_norm _ i))

theorem coordinate_growth {r p : ℕ} [Fact p.Prime]
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (theory : Decomposition r)
    (b : Fin r → Fin r → Fin r → Formula ℤ σ) (f : Fin r → Formula ℤ σ)
    (ev : MvPolynomial σ ℤ →+* ℤ_[p]) (t m k : ℕ)
    (hF : ∀ z ∈ equations b, ev (poly id z) = 0)
    (det : ∃ y ∈ layer (op ev b) ⊤ r,
      ¬ (p : ℤ_[p])^(t+1) ∣ functional (vec ev f) y)
    (deep : ∀ y ∈ layer (op ev b) ⊤ m, (p : ℤ_[p])^k ∣ functional (vec ev f) y) :
    k ≤ (2 * wordBound theory b f + 1) * 2^m * (t+1) := by
  obtain ⟨y,hy,hn⟩ := det
  have exists_word : ∃ x ∈ words b r, ¬ (p : ℤ_[p])^(t+1) ∣ ev (poly id (test f x)) := by
    by_contra! h
    apply hn
    refine word_induction ev b r (fun z => (p : ℤ_[p])^(t+1) ∣ functional (vec ev f) z)
      (by simp) ?_ ?_ ?_ y hy
    · intro u v hu hv
      rw [map_add]
      exact dvd_add hu hv
    · intro c u hu
      rw [map_smul,smul_eq_mul]
      exact dvd_mul_of_dvd_right hu _
    · intro x hx
      rw [← test_eval]
      exact h x hx
  obtain ⟨x,hx,ha⟩ := exists_word
  letI := integral_faithful p
  letI : IsUltrametricDist (Fin r → ℂ_[p]) := pi_ultra
  letI : IsUltrametricDist ((Fin r → ℂ_[p]) × (Fin r → ℂ_[p])) := prod_ultra
  letI : IsUltrametricDist (Coords (Fin r → ℂ_[p])) := prod_ultra
  let j := (completeEmbedding p).comp (algebraMap ℤ_[p] (integralClosure ℤ_[p] (PadicAlgCl p)))
  have ball (z : ℤ_[p]) : ‖j z‖ ≤ 1 := completeEmbedding_ball p _
  let B := op (j.comp ev) b
  let φ := functional (vec (j.comp ev) f)
  obtain ⟨sk,jac⟩ := (equations_iff (j.comp ev) b).mp (by
    intro z hz
    rw [RingHom.comp_apply,hF z hz,map_zero])
  have cyc (u v w) : B u (B v w) + B v (B w u) + B w (B u v) = 0 := by
    rw [show B u (B v w) = B (B u v) w + B v (B u w) from jac u v w]
    change B (B u v) w + B v (B u w) + B v (B w u) + B w (B u v) = 0
    have e₁ : B w u = -B u w := sk _ _
    have e₂ : B w (B u v) = -B (B u v) w := sk _ _
    rw [e₁,e₂,map_neg]; abel
  have alt (u) : B u u = 0 := by
    ext l
    have e : B u u l = -B u u l := congrFun (sk u u) l
    exact (mul_eq_zero.mp (show (2 : ℂ_[p]) * B u u l = 0 by
      rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp e)).resolve_left two_ne_zero
  obtain ⟨d,hd⟩ := integral_half ℂ_[p] p (completeEmbedding_small p)
  have growth := effective_growth b f (test f x) (equations b)
    (word_generic theory b f x hx) ev t ha hF (completeEmbedding p) (completeEmbedding_ball p)
    (completeEmbedding_prime p) (completeEmbedding_small p) B (fun _ _ _ => rfl)
    (bracket_bound j ball (fun a u v => ev (poly id (b a u v))) B (fun _ _ _ => rfl))
    cyc sk alt (residual_continuous j (fun a u v => ev (poly id (b a u v))) B (fun _ _ _ => rfl))
    φ (detector_bound j ball (vec ev f) φ (fun _ => rfl)) (fun _ => rfl)
    (integralBracket B) (fun _ _ => rfl) (coordinateLattice j r) (coordinateLattice_mem j)
    _ d hd (integral_prime_smul p) m k (coordinateLayer_bound ev b f j ball m k deep)
  exact growth.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (word_le theory b f x hx)) 1)))
end Q473Plus.Lie.Grid.Model
