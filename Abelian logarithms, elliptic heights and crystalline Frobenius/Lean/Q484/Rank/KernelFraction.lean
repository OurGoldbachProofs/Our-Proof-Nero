import Q484.Geometry.UniversalStatement
import Q484.Geometry.LineSections
import Q484.Local.ChartFraction

namespace Q484.Rank
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj Classical

variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem kernel_ray (x : E.points) (hx : E.project (fieldSource K) x = 0) :
    ∃ f : lineSource K ⟶ E.total, ∀ m : ℕ, linePoint (m : K) ≫ f = (m • x).toMul := by
  obtain ⟨v, hv⟩ := (E.exactness (fieldSource K) x).mp hx
  let φ := Scheme.ΓSpecIso (.of K)
  let s := fun i => (Scheme.ΓSpecIso (.of (Polynomial K))).inv
    (Polynomial.X * Polynomial.C (φ.hom (v i)))
  refine ⟨(E.kernel (lineSource K) s).toMul, fun m => ?_⟩
  have hs : (fun i => (linePoint (m : K)).left.appTop (s i)) = m • v := by
    funext i
    refine (linePoint_appTop_inv (m : K) (Polynomial.X * Polynomial.C (φ.hom (v i)))).trans ?_
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ← nsmul_eq_mul,
      map_nsmul, Pi.smul_apply]
    exact congrArg (fun z => m • z) (ConcreteCategory.congr_hom φ.hom_inv_id (v i))
  have hh := E.natural (linePoint (m : K)) s
  rw [hs, map_nsmul, hv] at hh
  exact congrArg Additive.toMul hh

set_option maxHeartbeats 600000 in
theorem kernel_fraction {ρ : Type} [Fintype ρ] (D : E.parameters ρ) (hD : E.goodParameters D)
    (x : E.points) (hx : E.project (fieldSource K) x = 0) (i : ρ) :
    ∃ a b : Polynomial K, a.eval 0 = 0 ∧ b.eval 0 ≠ 0 ∧
      ∀ m : ℕ, b.eval (m : K) ≠ 0 →
        ∃ hm, D.evalK (m • x).toMul hm i = a.eval (m : K) / b.eval (m : K) := by
  obtain ⟨f,hf⟩ := kernel_ray E x hx
  have hzero : linePoint (0 : K) ≫ f = E.origin := by simpa using hf 0
  have hmem : pointSupport E.total (linePoint (0 : K) ≫ f) ∈ D.U := hzero.symm ▸ D.he
  obtain ⟨a,b,hb,h⟩ := chart_fraction_value (K := K) (f.left ⁻¹ᵁ D.U)
    (f.left.app D.U (D.coord i))
    (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K)) (⊥ : PrimeSpectrum K)) hmem
  have hb0 : b.eval 0 ≠ 0 := hb
  have hv (t : K) (ht : b.eval t ≠ 0) (z : fieldSource K ⟶ E.total)
      (hz : linePoint t ≫ f = z) :
      ∃ hm, D.evalK z hm i = a.eval t / b.eval t := by
    subst z
    obtain ⟨hy, he⟩ := h (Polynomial.evalRingHom t) ht
    exact ⟨hy, he⟩
  refine ⟨a,b,?_,hb0,fun m hm => hv (m : K) hm _ (hf m)⟩
  obtain ⟨_,he⟩ := hv 0 hb0 E.origin hzero
  rw [hD.1 i] at he
  exact (div_eq_zero_iff.mp he.symm).resolve_right hb0

end Q484.Rank

