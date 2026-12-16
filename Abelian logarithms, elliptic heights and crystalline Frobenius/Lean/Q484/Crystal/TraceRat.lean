import Q484.Crystal.TraceFormulaCompose

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L] {V : WeierstrassCurve.Affine L}
    [V.IsElliptic] [DecidableEq V.FunctionField] {A : TraceAtlas V}

def TraceRat (A : TraceAtlas V) (u : V.Point → L) : Prop :=
  ∃ x : V.FunctionField, ∀ᶠ P in cofinite, (A.F P x).coeff 0 = u P

namespace TraceRat
variable {u v : V.Point → L}

theorem const (A : TraceAtlas V) (a : L) : TraceRat A (fun _ => a) := by
  refine ⟨algebraMap L V.FunctionField a, ?_⟩
  filter_upwards with P
  rw [(A.F P).commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.coeff_single_same]

theorem congr (hu : TraceRat A u) (e : ∀ᶠ P in cofinite, u P = v P) : TraceRat A v := by
  obtain ⟨x,h⟩ := hu
  exact ⟨x, (h.and e).mono fun _ t => t.1.trans t.2⟩

theorem add (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => u P + v P) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨x+y, ?_⟩
  filter_upwards [hx,hy] with P h k
  rw [map_add,HahnSeries.coeff_add,h,k]

theorem sub (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => u P - v P) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨x-y, ?_⟩
  filter_upwards [hx,hy] with P h k
  rw [map_sub,HahnSeries.coeff_sub,h,k]

theorem mul (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => u P * v P) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨x*y, ?_⟩
  filter_upwards [hx,hy,A.regular x,A.regular y] with P h k a b
  rw [map_mul,trace_coeff_zero_mul _ _ a b,h,k]

private theorem nz (A : TraceAtlas V) {x : V.FunctionField} (h : x ≠ 0) :
    ∀ᶠ P in cofinite, (A.F P x).coeff 0 ≠ 0 := by
  filter_upwards [A.regular x,A.regular x⁻¹] with P a b
  have e := trace_coeff_zero_mul _ _ a b
  rw [← map_mul, mul_inv_cancel₀ h, map_one] at e
  intro z
  simp [z] at e

theorem div (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => u P / v P) := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨y,hy⟩ := hv
  refine ⟨x/y, ?_⟩
  by_cases h : y = 0
  · subst y
    filter_upwards [hy] with P k
    simp [← k]
  filter_upwards [hx,hy,A.regular (x/y),A.regular y,nz A h] with P a b c d e
  rw [← a,← b]
  apply (eq_div_iff e).mpr
  rw [← trace_coeff_zero_mul _ _ c d,← map_mul,div_mul_cancel₀ x h]

theorem dichotomy (hu : TraceRat A u) (hv : TraceRat A v) :
    (∀ᶠ P in cofinite, u P = v P) ∨ (∀ᶠ P in cofinite, u P ≠ v P) := by
  obtain ⟨x,hx⟩ := hu.sub hv
  by_cases h : x = 0
  · left
    subst x
    filter_upwards [hx] with P k
    exact sub_eq_zero.mp (by simpa using k.symm)
  right
  filter_upwards [hx,nz A h] with P k e
  exact sub_ne_zero.mp (k ▸ e)

theorem negY (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => V.negY (u P) (v P)) := by
  have hn : TraceRat A (fun P => -v P) := by simpa only [zero_sub] using (const A 0).sub hv
  exact (hn.sub ((const A V.a₁).mul hu)).sub (const A V.a₃)

theorem sq (hu : TraceRat A u) : TraceRat A (fun P => u P ^ 2) := by
  simpa only [pow_two] using hu.mul hu

end TraceRat
end Q484.Crystal

