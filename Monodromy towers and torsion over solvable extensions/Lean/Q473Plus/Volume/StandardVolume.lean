import Q473Plus.Volume.ModelBounds
import Q473Plus.Volume.FiniteModel

open Module Filter Topology
namespace Q473Plus.Volume.Cartier

variable {I O : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)
    {K V : Type} [Field K] [∀ i, Algebra (R i) K] [∀ i, IsFractionRing (R i) K]
    [Field V] [Algebra ℂ K] [Algebra ℂ V] [Algebra K V] [IsScalarTower ℂ K V] [∀ i, Module (R i) V] [∀ i, IsScalarTower (R i) K V]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]
    [∀ i, Module.Finite (R i) (M i)]
    (f : ∀ i, M i →ₗ[R i] V) [∀ i, IsLocalizedModule (nonZeroDivisors (R i)) (f i)]

theorem volume_standard_charts
    (inter : ∀ i j, ∃ o, left o = i ∧ right o = j)
    (injective : ∀ o, Function.Injective (F o))
    (z : I → frameSections left right F G a) (hz : ∀ i, (z i).val i = 1)
    (generates : ∀ i, Algebra.adjoin ℂ (Set.range
      (fun s : frameSections left right F G a => s.val i)) = ⊤)
    {d : ℕ} (b : Module.Basis (Fin d) K V)
    (w : ℕ → I → K) (sections : ℕ → Submodule ℂ K) (pull : ℕ → Submodule ℂ V)
    [∀ k, FiniteDimensional ℂ (sections k)] [∀ k, FiniteDimensional ℂ (pull k)]
    (pull_mem : ∀ k x, x ∈ pull k ↔ ∀ i, w k i • x ∈ LinearMap.range (f i))
    {r : ℕ} {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) (hp : ∀ k, 0 < m k)
    {base : ℝ} (hs : Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
      finrank ℂ (sections k)) atTop (𝓝 base)) :
    ∃ n : ℕ, ∃ s : frameSections left right F G (fun o => a o ^ n),
      (∀ i, s.val i ≠ 0) ∧
      ∀ (lower upper : ℕ → Submodule ℂ K)
        [∀ k, FiniteDimensional ℂ (lower k)] [∀ k, FiniteDimensional ℂ (upper k)],
      (∀ k x, x ∈ lower k → ∀ i, ∃ t : R i, w k i * x = algebraMap (R i) K (s.val i * t)) →
      (∀ k x, (∀ i, IsLocalization.IsInteger (R i) (s.val i • (w k i * x))) → x ∈ upper k) →
      ∀ (minus : ∀ k, MemberRestriction (lower k) (sections k))
        (plus : ∀ k, MemberRestriction (sections k) (upper k))
        (p q : Polynomial ℝ), p.natDegree ≤ r → q.natDegree ≤ r →
      (∀ᶠ k in atTop, (finrank ℂ (minus k).Ample : ℝ) = p.eval (m k)) →
      (∀ᶠ k in atTop, (finrank ℂ (plus k).Ample : ℝ) = q.eval (m k)) →
      Tendsto (fun k => (Nat.factorial (r+1) : ℝ) / (m k) ^ (r+1) *
        finrank ℂ (pull k)) atTop (𝓝 ((d : ℝ) * base)) := by
  obtain ⟨n, s, hn, h⟩ := model_bounds left right F G a f inter injective z hz generates b
  refine ⟨n, s, hn, ?_⟩
  intro lower upper _ _ hl hu minus plus p q hdeg hdeg' hminus hplus
  exact finite_volume_formula b lower sections upper pull
    (fun k j x hx => (pull_mem k _).mpr ((h (w k)).1 j x (hl k x hx)))
    (fun k x hx j => hu k _ ((h (w k)).2 x ((pull_mem k x).mp hx) j))
    hm hp p q hdeg hdeg'
    (MemberRestriction.asymptotic minus p m hminus)
    (MemberRestriction.asymptotic plus q m hplus) hs

end Q473Plus.Volume.Cartier
