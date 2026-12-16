import Q484.Crystal.TraceFormulaExists
import Q484.Crystal.TraceGermPullback
import Q484.Crystal.InfPoints

namespace Q484.Crystal
open Filter MvPolynomial WeierstrassCurve.Affine

theorem trace_cofinite_preimages {X Y : Type*} (φ ψ : X → Y)
    (h : ∀ᶠ p in cofinite, φ p = ψ p) :
    ∀ᶠ q in cofinite, φ ⁻¹' ({q} : Set Y) = ψ ⁻¹' ({q} : Set Y) := by
  have bad := eventually_cofinite.mp h
  filter_upwards [(bad.image φ).eventually_cofinite_notMem,
    (bad.image ψ).eventually_cofinite_notMem] with q hφ hψ
  ext p
  change φ p = q ↔ ψ p = q
  by_cases hp : φ p = ψ p
  · rw [hp]
  exact ⟨fun e => (hφ ⟨p,hp,e⟩).elim,fun e => (hψ ⟨p,hp,e⟩).elim⟩

def TraceGenericFiber (L : Type*) [Field L] : Prop :=
  ∀ (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    (f : W.FunctionField →ₐ[L] V.FunctionField) (P Q : Bool → MvPolynomial Bool L),
    (∀ b, f (traceFormulaCoords W b) =
      aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b)) →
    ∃ ψ : V.Point → W.Point,
      (∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
        eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
          affineCoords W (ψ p) b) ∧
      (letI := f.toRingHom.toAlgebra
       ∀ᶠ q in cofinite, Nat.card (ψ ⁻¹' ({q} : Set W.Point)) =
         Field.finSepDegree W.FunctionField V.FunctionField)

set_option maxHeartbeats 900000 in
theorem trace_generic_fiber {L : Type*} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (law : TraceGenericFiber L)
    (V W : WeierstrassCurve.Affine L) [V.IsElliptic] [W.IsElliptic]
    (φ : V.Point →+ W.Point) (f : W.FunctionField →ₐ[L] V.FunctionField)
    (P Q : Bool → MvPolynomial Bool L)
    (hg : ∀ b, f (traceFormulaCoords W b) =
      aeval (traceFormulaCoords V) (P b) / aeval (traceFormulaCoords V) (Q b))
    (h : ∀ᶠ p in cofinite, ∀ b, eval (affineCoords V p) (Q b) ≠ 0 ∧
      eval (affineCoords V p) (P b) / eval (affineCoords V p) (Q b) =
        affineCoords W (φ p) b) :
    letI := f.toRingHom.toAlgebra
    ∃ q : W.Point, (φ ⁻¹' ({q} : Set W.Point)).Nonempty ∧
      Nat.card (φ ⁻¹' ({q} : Set W.Point)) = Field.finSepDegree W.FunctionField V.FunctionField := by
  classical
  obtain ⟨ψ,hψ,hc⟩ := law V W f P Q hg
  obtain ⟨A⟩ := trace_atlas V
  obtain ⟨B⟩ := trace_atlas W
  have hx : traceFormulaCoords W false ≠ 0 := by
    change traceGenericX W ≠ 0
    intro e
    have ox := B.ox
    rw [e, map_zero, HahnSeries.order_zero] at ox
    omega
  have hn : aeval (traceFormulaCoords V) (P false) ≠ 0 := by
    intro e
    have he := hg false
    rw [e,zero_div] at he
    exact hx (f.injective (he.trans (map_zero f).symm))
  have good : ∀ᶠ p in cofinite, φ p ≠ 0 ∧ φ p = ψ p := by
    filter_upwards [h,hψ,trace_formula_nonzero A (P false) hn] with p hp hq hne
    have ht := div_ne_zero hne (hp false).1
    have nonzero : φ p ≠ 0 := by
      intro e
      rw [(hp false).2,e] at ht
      exact ht rfl
    refine ⟨nonzero,affineCoords_inj W nonzero ?_ ?_⟩
    · intro e
      rw [(hq false).2,e] at ht
      exact ht rfl
    · exact funext fun b => (hp b).2.symm.trans (hq b).2
  have hk : Set.Finite (φ.ker : Set V.Point) :=
    (eventually_cofinite.mp good).subset (fun _ e a => a.1 e)
  have fin : Finite φ.ker := hk
  have inf : Infinite V.Point := infinite_affine_points V
  have same := trace_cofinite_preimages φ ψ (good.mono fun _ a => a.2)
  obtain ⟨p,he,hd⟩ := ((trace_kernel_cofinite φ).eventually (same.and hc)).exists
  exact ⟨φ p,⟨p,rfl⟩,(congrArg (fun s : Set V.Point => Nat.card s) he).trans hd⟩

end Q484.Crystal
