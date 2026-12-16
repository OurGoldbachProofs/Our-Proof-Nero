import Q473Plus.Volume.StandardDenominator
import Q473Plus.Volume.BasisChart

namespace Q473Plus.Volume.Cartier

variable {I O : Type} [Fintype I] {R : I → Type} [∀ i, CommRing (R i)]
    [∀ i, Algebra ℂ (R i)] [∀ i, IsDomain (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (a : ∀ o, (T o)ˣ)
    {K V : Type} [Field K] [∀ i, Algebra (R i) K] [∀ i, IsFractionRing (R i) K]
    [AddCommGroup V] [Module K V] [∀ i, Module (R i) V] [∀ i, IsScalarTower (R i) K V]
    {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (R i) (M i)]
    [∀ i, Module.Finite (R i) (M i)]
    (f : ∀ i, M i →ₗ[R i] V) [∀ i, IsLocalizedModule (nonZeroDivisors (R i)) (f i)]

theorem model_bounds
    (inter : ∀ i j, ∃ o, left o = i ∧ right o = j)
    (injective : ∀ o, Function.Injective (F o))
    (z : I → frameSections left right F G a) (hz : ∀ i, (z i).val i = 1)
    (generates : ∀ i, Algebra.adjoin ℂ (Set.range
      (fun s : frameSections left right F G a => s.val i)) = ⊤)
    {d : ℕ} (b : Module.Basis (Fin d) K V) :
    ∃ n : ℕ, ∃ s : frameSections left right F G (fun o => a o ^ n),
      (∀ i, s.val i ≠ 0) ∧ ∀ w : I → K,
      (∀ j (x : K), (∀ i, ∃ r : R i, w i * x = algebraMap (R i) K (s.val i * r)) →
        ∀ i, w i • (x • b j) ∈ LinearMap.range (f i)) ∧
      (∀ x : V, (∀ i, w i • x ∈ LinearMap.range (f i)) → ∀ j i,
        IsLocalization.IsInteger (R i) (s.val i • (w i * b.equivFun x j))) := by
  choose den hden using fun i => uniform_chart_denominator (f i) b
  obtain ⟨n, s, hs⟩ := standard_denominator left right F G a inter injective z hz generates
    (fun i => (den i).val) (fun i => mem_nonZeroDivisors_iff_ne_zero.mp (den i).property)
  refine ⟨n, s, fun i => (hs i).2, fun w => ⟨?_, ?_⟩⟩
  · exact fun j x hx i => (hden i _ (hs i).1 (w i)).1 j x (hx i)
  · exact fun x hx j i => (hden i _ (hs i).1 (w i)).2 x (hx i) j

end Q473Plus.Volume.Cartier
