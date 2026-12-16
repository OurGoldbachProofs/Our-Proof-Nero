import Q484.Crystal.TraceOrbit
import Q484.Crystal.TraceConstant
import Q484.Crystal.TraceInvariant
import Q484.Crystal.TraceRational

namespace Q484.Crystal
open WeierstrassCurve IntermediateField Module
variable {L U : Type*} [Field L] [Field U] [Algebra L U]
theorem trace_geometric {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U] [FaithfulSMul H U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)

    (degree : ∀ u ∈ invariantPart H R, (∀ i : ℤ, i < -1 → (f u).coeff i = 0) →
      (¬ ∃ b : L, u = algebraMap L U b) →
      0 < finrank (adjoin L ({u} : Set U)) U ∧
      finrank (adjoin L ({u} : Set U)) U ≤ Nat.card H)
    (genus : ∀ u : U, adjoin L ({u} : Set U) ≠
      FixedPoints.intermediateField (F := L) (E := U) H)
    (V : WeierstrassCurve L) (x y u v : U)
    (hx : x ∈ invariantPart H R) (hy : y ∈ invariantPart H R)
    (hu : ∀ a : H, a • u ∈ R) (hv : ∀ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)
    (reg : ∀ a : H, a ≠ 1 → 0 ≤ (f (a • u)).order ∧ 0 ≤ (f (a • v)).order)
    (h₁ : V.a₁ ∈ K) (h₂ : V.a₂ ∈ K) (h₃ : V.a₃ ∈ K)
    (cu : ∀ n, (f u).coeff n ∈ K) (cv : ∀ n, (f v).coeff n ∈ K)
    (shift : ∀ a : H, a ≠ 1 → ∃ i j : L, i ∈ K ∧ j ∈ K ∧
      chordEquations (V.map (algebraMap L U)) u v (algebraMap L U i) (algebraMap L U j)
        (a • u) (a • v)) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  refine trace_orbit K W f (invariantPart H R) (fun _ hz => hz.2) degree genus V x y u v
    hx hy (trace_mem_invariantPart H R u hu) (trace_mem_invariantPart H R v hv)
    ox oy ou ov h src reg ?_
  refine trace_orbit_rational K (traceLaurentMap K).fieldRange ?_ f
    (V.map (algebraMap L U)) (trace_constant_mem K f h₁) (trace_constant_mem K f h₂)
    (trace_constant_mem K f h₃) u v ((traceLaurentMap_mem_iff K _).mpr cu)
    ((traceLaurentMap_mem_iff K _).mpr cv) ?_
  · rintro _ ⟨w,rfl⟩
    exact traceLaurentMap_coeff_mem K w
  · intro a ha
    obtain ⟨i,j,hi,hj,he⟩ := shift a ha
    exact ⟨_,_,trace_constant_mem K f hi,trace_constant_mem K f hj,trace_ne_constant f ou i,he⟩

end Q484.Crystal
