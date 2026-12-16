import Q484.Crystal.TraceGeometricLaws
import Q484.Crystal.TraceRat

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

variable {L O : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    [Ring O] {V W : WeierstrassCurve.Affine L} [V.IsElliptic] [W.IsElliptic]

private theorem trace_coset_eventually {P Q : Type*} [AddCommGroup P] [AddCommGroup Q]
    (φ : P →+ Q) [Infinite φ.ker] (r : Q → Prop)
    (h : ∀ᶠ x in cofinite, r (φ x)) (a : P) : r (φ a) := by
  have inj : Function.Injective (fun x : φ.ker => a + x.val) :=
    fun _ _ e => Subtype.ext (add_left_cancel e)
  obtain ⟨x,hx⟩ := (inj.tendsto_cofinite.eventually h).exists
  change r (φ (a + x.val)) at hx
  rwa [map_add,show φ x.val = 0 from x.property,add_zero] at hx

theorem trace_rational_finite (φ : V.Point →+ W.Point) (hφ : TraceRationalMap φ)
    (hne : φ ≠ 0) (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P)) :
    Finite φ.ker := by
  classical
  by_contra hn
  haveI : Infinite φ.ker := ⟨hn⟩
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨P,Q,h⟩ := hφ
  have rat (b : Bool) : TraceRat A (fun a => affineCoords W (φ a) b) := by
    refine ⟨aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b),?_⟩
    filter_upwards [h,trace_rational_formula A (P b) (Q b)] with a ha hr
    exact (hr (ha b).1).trans (ha b).2
  have zero (a : V.Point) (b : Bool) : affineCoords W (φ a) b = 0 := by
    rcases (rat b).dichotomy (TraceRat.const A 0) with e|e
    · exact trace_coset_eventually φ (fun y => affineCoords W y b = 0) e a
    have t := trace_coset_eventually φ (fun y => affineCoords W y b ≠ 0) e 0
    rw [map_zero] at t
    exact (t rfl).elim
  apply hne
  apply AddMonoidHom.ext
  intro a
  change φ a = 0
  obtain ⟨x,hx⟩ := two a
  change (2 : ℕ) • x = a at hx
  rw [← hx,map_nsmul,two_nsmul]
  by_cases h0 : φ x = 0
  · rw [h0,add_zero]
  by_contra h2
  have eq : φ x + φ x = φ x := by
    apply affineCoords_inj W h2 h0
    rw [← map_add]
    funext b
    exact (zero (x+x) b).trans (zero x b).symm
  exact h0 (add_left_cancel (eq.trans (add_zero (φ x)).symm))

theorem trace_end_law_of_rational_two (ρ : O →+* AddMonoid.End V.Point)
    (faithful : Function.Injective ρ)
    (two : Function.Surjective (fun P : V.Point => (2 : ℕ) • P))
    (image : ∀ φ : V.Point →+ V.Point, TraceRationalMap φ ↔ ∃ z, ρ z = φ) :
    TraceEndLaw V ρ := by
  refine trace_end_law_of_rational ρ faithful ?_ image
  intro x hx
  exact trace_rational_finite (ρ x) ((image _).mpr ⟨x,rfl⟩)
    (fun e => hx (faithful (e.trans (map_zero ρ).symm))) two

end Q484.Crystal

