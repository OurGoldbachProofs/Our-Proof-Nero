import Q484.Crystal.TraceIsogeny
import Q484.Crystal.SliceScalar

namespace Q484.Crystal
open WeierstrassCurve Polynomial

inductive PrimeToPChart {k L : Type*} [Field k] [Field L] [Algebra k L]
    (j : L) (W : WeierstrassCurve L) : Prop where
  | mk {P U H : Type*} [Field U] [Algebra L U] [DecidableEq U] [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (K : Subfield L)
    (sep : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {j}) b)
    (F : P → U →ₐ[L] LaurentSeries L) (o : P) (kernel : H → P)
    (translate : ∀ a : H, ∀ z : U, F (kernel a) z = F o (a • z))

    (T : WeierstrassCurve K) (V : WeierstrassCurve L) (hV : V = T.map K.subtype)
    (x y u v : U)
    (affine : traceAffineValuations F (Algebra.adjoin L ({u,v} : Set U)))
    (inv : ∀ a : H, a • x = x ∧ a • y = y)
    (pole : ∀ q ∉ Set.range kernel, 0 ≤ (F q x).order ∧ 0 ≤ (F q y).order)
    (source : ∀ q ∉ Set.range kernel, ∀ a : H, 0 ≤ (F q (a • u)).order ∧ 0 ≤ (F q (a • v)).order)
    (ox : (F o x).order = -2) (oy : (F o y).order = -3)
    (ou : (F o u).order = -2) (ov : (F o v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (z : -F o u / F o v = algebraMap (PowerSeries L) (LaurentSeries L) PowerSeries.X)
    (hp : WeierstrassCurve.Affine.Nonsingular (V.map (algebraMap L U)) u v)
    (shift : ∀ a : H, a ≠ 1 → traceAffineShift K (V.map (algebraMap L U)) u v hp a) :
    PrimeToPChart (k := k) j W

theorem slice_scalar_of_chart {k L O M D : Type*} [Field k] [Field L] [Infinite L] [Algebra k L]
    [Ring O] [Module.Free ℤ O] [AddCommGroup M]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic] (l : Fin 5)
    (h : (sliceLine E l).c₄ ^ 3 ≠ C E.j * (sliceLine E l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g)
    (W : ℕ → WeierstrassCurve L) [∀ n, (W n).IsElliptic]
    (start : W 0 = (sliceLine E l).map g.toRingHom)
    (twist : ∀ n, (W (n+1)).j ^ p = (W n).j)
    (Sep : ℕ → ℕ → Prop)
    (step : ∀ n d, 0 < d → Sep n d → p ∣ d → Sep (n+1) (d/p))
    (chart : ∀ n d, 0 < n → 0 < d → Sep n d → ¬ p ∣ d →
      PrimeToPChart (k := k) (W 0).j (W n))
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (compV : D → O) (compF : O → D) (fv : ∀ y, compV (compF y) = p • y)
    (factor : ∀ x : O, act x = 0 → ∃ δ, compV δ = x)
    (sep : D → Prop) (insep : ∀ δ, ¬ sep δ → ∃ y, compF y = δ)
    (degree : ∀ δ, compV δ ≠ 0 → sep δ → ∃ e : ℕ, 0 < e ∧ Sep 0 (p*e))
    (x : O) : ∃ m : ℤ, x = (m : O) := by
  have hj : Transcendental k (W 0).j := by
    haveI := slice_elliptic E l g hg
    have e : (W 0).j = ((sliceLine E l).map g.toRingHom).j := by
      exact j_eq_of_change _ _ 1 (by rw [one_smul,start])
    rw [e]
    exact slice_generic_any E l h g hg
  have pow (n : ℕ) : (W n).j ^ (p ^ n) = (W 0).j := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_mul,twist,ih]
  refine verschiebung_scalar p (Fact.out : p.Prime).one_lt act t ht ?_ x
  intro u h0 hu
  obtain ⟨δ,rfl⟩ := factor u h0
  by_cases hs : sep δ
  · obtain ⟨e,he,hd⟩ := degree δ hu hs
    obtain ⟨a,r,ha,hr,_,hp,hs'⟩ := verschiebung_degree (Fact.out : p.Prime) Sep step
      (Nat.mul_pos (Fact.out : p.Prime).pos he) hd (dvd_mul_right p e)
    cases chart a r ha hr hs' hp with
    | mk K hK F o kernel translate T V hV x y u v affine inv pole source ox oy ou ov hxy src z hP shift =>
      exact (trace_isogeny_obstruction K (W a) _ hj ha (pow a) hK F o kernel translate T V hV
        x y u v affine inv pole source ox oy ou ov hxy src z hP shift).elim
  obtain ⟨y,rfl⟩ := insep δ hs
  exact ⟨y,fv y⟩

end Q484.Crystal
