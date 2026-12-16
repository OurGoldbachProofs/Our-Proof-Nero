import Q484.Crystal.TraceSep

namespace Q484.Crystal
open WeierstrassCurve Polynomial

theorem slice_scalar_of_trace_sep {k L O M D : Type*} [Field k] [Field L] [Infinite L]
    [DecidableEq L] [IsAlgClosed L] [Algebra k L]
    [Ring O] [Module.Free ℤ O] [AddCommGroup M]
    {p : ℕ} [Fact p.Prime] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic] (l : Fin 5)
    (h : (sliceLine E l).c₄ ^ 3 ≠ C E.j * (sliceLine E l).Δ)
    (g : k[X] →ₐ[k] L) (hg : Function.Injective g)
    (W : ℕ → WeierstrassCurve L) [∀ n, (W n).IsElliptic]
    (start : W 0 = (sliceLine E l).map g.toRingHom)
    (twist : ∀ n, (W (n+1)).j ^ p = (W n).j)
    (K : Subfield L) (hK : ∀ b ∈ K, IsSeparable (IntermediateField.adjoin k {(W 0).j}) b)
    (T : WeierstrassCurve K) [T.IsElliptic]
    (torsion : ∀ d : ℕ, 0 < d → ¬ p ∣ d →
      ∀ Q : (T.map K.subtype).toAffine.Point, d • Q = 0 →
      ∃ P : T.toAffine.Point, traceKernelPoint T L P = Q)
    (step : ∀ n d, 0 < d → TraceSep (W n).toAffine (W 0).toAffine d →
      p ∣ d → TraceSep (W (n+1)).toAffine (W 0).toAffine (d/p))
    (dual : ∀ n d, 0 < d → ¬ p ∣ d → TraceSep (W n).toAffine (W 0).toAffine d →
      TraceSep (T.map K.subtype).toAffine (W n).toAffine d)
    (act : O →+* AddMonoid.End M) (t : M) (ht : ∀ z : M, ∃ a : ℤ, a • t = z)
    (compV : D → O) (compF : O → D) (fv : ∀ y, compV (compF y) = p • y)
    (factor : ∀ x : O, act x = 0 → ∃ δ, compV δ = x)
    (sep : D → Prop) (insep : ∀ δ, ¬ sep δ → ∃ y, compF y = δ)
    (degree : ∀ δ, compV δ ≠ 0 → sep δ → ∃ e : ℕ, 0 < e ∧
      TraceSep (W 0).toAffine (W 0).toAffine (p*e))
    (x : O) : ∃ m : ℤ, x = (m : O) :=
  slice_scalar_of_chart E l h g hg W start twist
    (fun n => TraceSep (W n).toAffine (W 0).toAffine) step
    (fun n d _ hd H hp => trace_sep_chart (W 0).j K hK T (W n).toAffine d
      (torsion d hd hp) (dual n d hd hp H)) act t ht compV compF fv factor sep insep degree x

end Q484.Crystal
