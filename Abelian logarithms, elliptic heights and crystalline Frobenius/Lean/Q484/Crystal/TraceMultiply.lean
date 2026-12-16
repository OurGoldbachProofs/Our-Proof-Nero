import Q484.Crystal.TraceRat

namespace Q484.Crystal
open Filter WeierstrassCurve.Affine

variable {L : Type*} [Field L] [DecidableEq L] {V : WeierstrassCurve.Affine L}
    [V.IsElliptic] [DecidableEq V.FunctionField] {A : TraceAtlas V}

theorem TraceRat.slope {x y u v : V.Point → L}
    (hx : TraceRat A x) (hy : TraceRat A y) (hu : TraceRat A u) (hv : TraceRat A v) :
    TraceRat A (fun P => V.slope (x P) (u P) (y P) (v P)) := by
  rcases hx.dichotomy hu with eq|ne
  · rcases hy.dichotomy (hu.negY hv) with e|n
    · apply (TraceRat.const A 0).congr
      filter_upwards [eq,e] with P a b
      simp only [WeierstrassCurve.Affine.slope,if_pos a,if_pos b]
    · have t := ((((TraceRat.const A 3).mul hx.sq).add
        (((TraceRat.const A 2).mul (TraceRat.const A V.a₂)).mul hx)).add
        (TraceRat.const A V.a₄)).sub ((TraceRat.const A V.a₁).mul hy)
      apply (t.div (hy.sub (hx.negY hy))).congr
      filter_upwards [eq,n] with P a b
      simp only [WeierstrassCurve.Affine.slope,if_pos a,if_neg b]
  apply ((hy.sub hv).div (hx.sub hu)).congr
  filter_upwards [ne] with P a
  simp only [WeierstrassCurve.Affine.slope,if_neg a]

def TraceRatPoint (A : TraceAtlas V) (f : V.Point → V.Point) : Prop :=
  (∀ᶠ P in cofinite, f P = 0) ∨
    (∀ᶠ P in cofinite, f P ≠ 0) ∧
    TraceRat A (fun P => affineCoords V (f P) false) ∧
    TraceRat A (fun P => affineCoords V (f P) true)

theorem TraceRatPoint.congr {f g : V.Point → V.Point} (hf : TraceRatPoint A f)
    (e : ∀ᶠ P in cofinite, f P = g P) : TraceRatPoint A g := by
  rcases hf with h|⟨h,hx,hy⟩
  · exact Or.inl ((h.and e).mono fun _ t => t.2.symm.trans t.1)
  exact Or.inr ⟨(h.and e).mono fun _ t => fun e => t.1 (t.2.trans e),
    hx.congr (e.mono fun P hP => by rw [hP]), hy.congr (e.mono fun P hP => by rw [hP])⟩

set_option maxHeartbeats 750000 in
theorem TraceRatPoint.add {f g : V.Point → V.Point} (hf : TraceRatPoint A f)
    (hg : TraceRatPoint A g) : TraceRatPoint A (fun P => f P + g P) := by
  rcases hf with z|⟨nf,hx,hy⟩
  · apply hg.congr
    filter_upwards [z] with P h
    rw [h,zero_add]
  rcases hg with z|⟨ng,hu,hv⟩
  · apply TraceRatPoint.congr (f := f) (Or.inr ⟨nf,hx,hy⟩)
    filter_upwards [z] with P h
    rw [h,add_zero]
  let x := fun P => affineCoords V (f P) false
  let y := fun P => affineCoords V (f P) true
  let u := fun P => affineCoords V (g P) false
  let v := fun P => affineCoords V (g P) true
  have br : (∀ᶠ P in cofinite, x P = u P ∧ y P = V.negY (u P) (v P)) ∨
      (∀ᶠ P in cofinite, ¬(x P = u P ∧ y P = V.negY (u P) (v P))) := by
    rcases hx.dichotomy hu with h|h
    · rcases hy.dichotomy (hu.negY hv) with k|k
      · exact Or.inl (h.and k)
      · exact Or.inr (k.mono fun _ a b => a b.2)
    exact Or.inr (h.mono fun _ a b => a b.1)
  rcases br with h|h
  · left
    filter_upwards [nf,ng,h] with P a b c
    unfold x y u v at c
    revert a b c
    generalize f P = D
    generalize g P = E
    intro a b c
    cases D with
    | zero => exact (a rfl).elim
    | some x₁ y₁ h₁ =>
      cases E with
      | zero => exact (b rfl).elim
      | some x₂ y₂ h₂ => exact Point.add_of_Y_eq c.1 c.2
  let s := fun P => V.slope (x P) (u P) (y P) (v P)
  have hs : TraceRat A s := hx.slope hy hu hv
  have hr : TraceRat A (fun P => V.addX (x P) (u P) (s P)) :=
    (((hs.sq.add ((TraceRat.const A V.a₁).mul hs)).sub (TraceRat.const A V.a₂)).sub hx).sub hu
  have ht : TraceRat A (fun P => V.addY (x P) (u P) (y P) (s P)) :=
    hr.negY ((hs.mul (hr.sub hx)).add hy)
  have e : ∀ᶠ P in cofinite, f P + g P ≠ 0 ∧
      V.addX (x P) (u P) (s P) = affineCoords V (f P + g P) false ∧
      V.addY (x P) (u P) (y P) (s P) = affineCoords V (f P + g P) true := by
    filter_upwards [nf,ng,h] with P a b c
    unfold s x y u v
    unfold x y u v at c
    revert a b c
    generalize f P = D
    generalize g P = E
    intro a b c
    cases D with
    | zero => exact (a rfl).elim
    | some x₁ y₁ h₁ =>
      cases E with
      | zero => exact (b rfl).elim
      | some x₂ y₂ h₂ =>
        have hn : ¬(x₁ = x₂ ∧ y₁ = V.negY x₂ y₂) := c
        rw [Point.add_some hn]
        exact ⟨Point.some_ne_zero _,rfl,rfl⟩
  exact Or.inr ⟨e.mono fun _ t => t.1,hr.congr (e.mono fun _ t => t.2.1),
    ht.congr (e.mono fun _ t => t.2.2)⟩

theorem trace_rat_nsmul (A : TraceAtlas V) (d : ℕ) :
    TraceRatPoint A (fun P => d • P) := by
  induction d with
  | zero => exact Or.inl (Eventually.of_forall fun P => zero_smul ℕ P)
  | succ d ih =>
    have h : TraceRatPoint A (fun P => P) := Or.inr
      ⟨Filter.eventually_cofinite.mpr (by simp),
       ⟨traceGenericX V,(trace_atlas_eval A).mono fun _ t => t.1⟩,
       ⟨traceGenericY V,(trace_atlas_eval A).mono fun _ t => t.2⟩⟩
    exact (ih.add h).congr (Eventually.of_forall fun P => by rw [succ_nsmul])

theorem trace_multiply_eval [IsAlgClosed L] [Infinite L] (A : TraceAtlas V)
    (d : ℕ) (m : V.Point →+ V.Point) [Finite m.ker] (hm : ∀ P, m P = d • P) :
    ∃ pull : V.FunctionField →ₐ[L] V.FunctionField, tracePullEval A m pull := by
  haveI : Infinite V.Point := infinite_affine_points V
  have h : TraceRatPoint A (fun P => m P) :=
    (trace_rat_nsmul A d).congr (Eventually.of_forall fun P => (hm P).symm)
  rcases h with z|⟨_,⟨x,hx⟩,⟨y,hy⟩⟩
  · have hn := (trace_kernel_cofinite m).eventually
      (show ∀ᶠ P : V.Point in cofinite, P ≠ 0 from Filter.eventually_cofinite.mpr (by simp))
    obtain ⟨P,hP,hne⟩ := (z.and hn).exists
    exact (hne hP).elim
  obtain ⟨pull,e₁,e₂,_⟩ := trace_rational_pullback A A m x y (hx.and hy)
  refine ⟨pull,?_⟩
  unfold tracePullEval
  rw [e₁,e₂]
  exact hx.and hy

end Q484.Crystal

