import Q473Plus.Exact.EmbeddedChart
import Q473Plus.Exact.GeneratedChart
import Q473Plus.Exact.UniformTower
import Q473Plus.Exact.Powerful
import Q473Plus.Exact.Normalized
import Q473Plus.Exact.Primitive
import Q473Plus.Exact.ProductWords

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie Q473Plus.Cad NormedSpace
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]
    {V G S I J : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite S]

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A] [CompleteSpace A]
    [Module ℤ_[p] A] [Module.IsTorsionFree ℤ_[p] A] [ContinuousSMul ℤ_[p] A]
    [TotallyDisconnectedSpace Aˣ]

theorem matrixGroupSpectrum {K : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (D : (I → ℚ_[p]) → Module.End ℤ_[p] V)
    (cd : Continuous fun x : (I → ℚ_[p]) × V => D x.1 x.2)
    (zero : ∀ x, D 0 x = 0) (unit : ∀ x, D 1 x = x)
    (act : ∀ a c x, D a (D c x) = D (a*c) x)
    (hom : ∀ a x y, b (D a x) (D a y) = D a (D a (b x y)))
    (F : S → Submodule ℤ_[p] V) (inj : Function.Injective F)
    (fg : ∀ s, (F s).FG)
    (inner : ∀ s, (scaled (p : ℤ_[p]) 12 (F s) : Set V) ∈ 𝓝 (0 : V))
    (coord : I → K → V → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = a i * coord i j x)
    (integral : ∀ s x, x ∈ F s → ∀ i j, ‖coord i j x‖ ≤ 1)
    (primitive : ∀ s i, ∃ x ∈ F s, ∃ j, ‖coord i j x‖ = 1)
    (u : ℕ → S) (d : ℕ → I → ℤ)
    (diverge : ∀ i (c : ℚ), ∃ k, ∀ n ≥ k, c < (d n i : ℚ))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (ι : V →ₗ[ℤ_[p]] A) (hi : Function.Injective ι)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B (ι x) (ι y) = ι (b x y))
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (P : Submodule ℤ_[p] A)
    (small : ∀ x ∈ P, x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (left : ∀ x ∈ P, matrixLog hr (exp x) = x)
    (series : ∀ x ∈ P, ∀ y ∈ P, ∃ (w t : A) (f : J → A),
      exp x * exp y = exp (x+y+w) ∧ (2 : ℤ_[p]) • t = B x y ∧
      HasSum f (w-t) ∧ ∀ i, higherWord B p (Submodule.span ℤ_[p] {x,y}) 0 (f i))
    (H : ℕ → Subgroup Aˣ) (dec : Antitone H) (closed : ∀ n, IsClosed (H n : Set Aˣ))
    (right : ∀ g ∈ H 0, exp (matrixLog hr g.val) = g.val)
    (bound : ∀ g ∈ H 0, matrixLog hr g.val ∈ P)
    (L : ℕ → Submodule ℤ_[p] V)
    (span : ∀ n, Submodule.span ℤ_[p] ((fun g : Aˣ => matrixLog hr g.val) ''
      (H n : Set Aˣ)) = (L n).map ι)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup Aˣ).topologicalClosure)
    (form : ∀ n, L n = (F (u n)).map (D fun i => (p : ℚ_[p]) ^ d n i))
    (gs : ∀ (U : Subgroup Aˣ) (M : Submodule ℤ_[p] A), M.FG → M ≤ P →
      (∀ x ∈ M, ∀ y ∈ M, B x y ∈ scaled (p : ℤ_[p]) 12 M) →
      (∀ g : Aˣ, g ∈ U ↔ ∃ x ∈ M, exp x = g.val) →
      (fun g : Aˣ => matrixLog hr g.val) ''
        ((⁅U,U⁆ : Subgroup Aˣ).topologicalClosure : Set Aˣ) = (bracketSpan B M : Set A)) :
    ∃ q : ℕ, 0 < q ∧ (∀ᶠ n in atTop, u (n+q) = u n) ∧
      ∀ i, ∃ (r : ℚ) (c : ℕ → ℚ), 0 < r ∧ Function.Periodic c q ∧
        ∀ᶠ n in atTop, (d n i : ℚ) = r*2^n + c n := by
  let w := fun (a : I → ℤ) (i : I) => (p : ℚ_[p]) ^ a i
  have limit : Tendsto (fun n => w (d n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : Tendsto (fun n => (d n i).toNat) atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      obtain ⟨N,hN⟩ := diverge i k
      filter_upwards [eventually_ge_atTop N] with n hn
      have h : (k : ℤ) < d n i := by exact_mod_cast hN n hn
      omega
    apply ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(p : ℚ_[p])‖ < 1 from Padic.norm_p_lt_one)).comp ht).congr'
    obtain ⟨N,hN⟩ := diverge i 0
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : 0 < d n i := by exact_mod_cast hN n hn
    simp only [Function.comp_apply,w,← zpow_natCast,Int.toNat_of_nonneg h.le]
  have hp := eventualPowerful b cb D cd zero hom F
    (fun s => Submodule.isCompact_of_fg (fg s)) inner u _ limit
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have add (a c : I → ℤ) : w (a+c) = w a * w c := by
    funext i
    exact zpow_add₀ (show (p : ℚ_[p]) ≠ 0 by exact_mod_cast (Fact.out : p.Prime).ne_zero) _ _
  obtain ⟨depth,norm⟩ := primitiveDepth (fun a => D (w a)) F coord
    (fun a => diag (w a)) integral primitive
  refine normalizedSpectrum b (fun a => D (w a)) ?_ ?_ ?_ F inj depth norm u d N ?_ diverge
  · intro a c x
    rw [act,add]
  · intro x
    rw [show w 0 = 1 by funext i; simp [w],unit]
  · intro a x y
    rw [hom,act,add]
  · intro n hn
    rw [← form,← form]
    have finite : (L n).FG := by rw [form]; exact (fg _).map _
    have power : ∀ x ∈ L n, ∀ y ∈ L n, b x y ∈ scaled (p : ℤ_[p]) 12 (L n) := by
      rw [form]; exact hN n hn
    have sub := dec (Nat.zero_le n)
    have eq := embeddedChart hr ι b B br jac P small left series (L n) finite power (H n)
      (closed n) (fun g hg => right g (sub hg)) (fun g hg => bound g (sub hg)) (span n)
    have le : (L n).map ι ≤ P := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      exact bound g (sub hg)
    have h := gs (H n) ((L n).map ι) (finite.map _) le (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,e⟩ := power x hx y hy
      change (p : ℤ_[p])^12 • z = b x y at e
      refine ⟨ι z,⟨z,hz,rfl⟩,?_⟩
      change (p : ℤ_[p])^12 • ι z = B (ι x) (ι y)
      rw [br,← e,map_smul]) (by
      intro g
      rw [eq]
      constructor
      · rintro ⟨x,hx,he⟩
        exact ⟨_,⟨x,hx,rfl⟩,he⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,he⟩
        exact ⟨x,hx,he⟩)
    have bm : bracketSpan B ((L n).map ι) = (bracketSpan b (L n)).map ι := by
      apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨b x y,Submodule.subset_span ⟨x,hx,y,hy,rfl⟩,(br x y).symm⟩
      · apply Submodule.map_le_iff_le_comap.mpr
        apply Submodule.span_le.mpr
        rintro _ ⟨x,hx,y,hy,rfl⟩
        exact Submodule.subset_span ⟨ι x,⟨x,hx,rfl⟩,ι y,⟨y,hy,rfl⟩,br x y⟩
    apply Submodule.map_injective_of_injective hi
    rw [← span,step,h,Submodule.span_eq,bm]

end Q473Plus.Exact

