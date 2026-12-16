import Q473Plus.Exact.Powerful
import Q473Plus.Exact.Normalized
import Q473Plus.Exact.Primitive
import Q473Plus.Exact.ProductWords

namespace Q473Plus.Exact
open Filter Topology Q473Plus.Lie
open scoped commutatorElement

variable {p : ℕ} [Fact p.Prime]
    {V G S I J : Type*} [AddCommGroup V] [Module ℤ_[p] V] [Module.IsTorsionFree ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [ContinuousSMul ℤ_[p] V]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Finite S]

theorem logSpectrum {K T : Type*}
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (cb : Continuous fun x : V × V => b x.1 x.2)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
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
    (log : G → V) (cont : Continuous log) (one : log 1 = 0) (inv : ∀ x, log x⁻¹ = -log x)
    (H : ℕ → Subgroup G)
    (step : ∀ n, H (n+1) = (⁅H n,H n⁆ : Subgroup G).topologicalClosure)
    (L : ℕ → Submodule ℤ_[p] V)
    (span : ∀ n, Submodule.span ℤ_[p] (log '' (H n : Set G)) = L n)
    (form : ∀ n, L n = (F (u n)).map (D fun i => (p : ℚ_[p]) ^ d n i))
    (prod : ∀ n x y, log x ∈ layer b (L n) 1 → log y ∈ layer b (L n) 1 →
      ∃ (t : V) (f : T → V), (2 : ℤ_[p]) • t = b (log x) (log y) ∧
        HasSum f (log (x*y) - (log x + log y) - t) ∧
          ∀ i, higherWord b p (L n) 0 (f i))
    (comm : ∀ n, ∀ x ∈ H n, ∀ y ∈ H n, ∃ f : J → V,
      HasSum f (log ⁅x,y⁆ - b (log x) (log y)) ∧ ∀ j, higherWord b p (L n) 0 (f j)) :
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
    rw [← form,← form,← span (n+1),step]
    have power : ∀ x ∈ L n, ∀ y ∈ L n, b x y ∈ scaled (p : ℤ_[p]) 12 (L n) := by
      rw [form]
      exact hN n hn
    have finite : (L n).FG := by rw [form]; exact (fg _).map _
    refine padicDerivedFromWords b (L n) jac power log (H n) finite (span n) cont one inv
      ?_ (comm n)
    intro x y hx hy
    obtain ⟨t,f,half,sum,words⟩ := prod n x y hx hy
    exact productWords b (L n) finite jac power _ _ _ t hx hy half f sum words

end Q473Plus.Exact
