import Q484.Crystal.TraceGeometric
import Q484.Crystal.TraceNoSimple
import Q484.Crystal.TraceTranslation

namespace Q484.Crystal
open WeierstrassCurve
variable {L U : Type*} [Field L] [Infinite L] [Field U] [Algebra L U]
theorem trace_free_quotient {H : Type*} [Group H] [Fintype H]
    [MulSemiringAction H U] [SMulCommClass H L U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Subalgebra L U)

    (regular : ∀ z ∈ R, (∀ a : H, a • z = z) →
      (∀ i : ℤ, i < 0 → (f z).coeff i = 0) → ∃ b : L, z = algebraMap L U b)
    (V : WeierstrassCurve L) (x y u v : U)
    (hx : x ∈ invariantPart H R.toSubmodule) (hy : y ∈ invariantPart H R.toSubmodule)
    (hu : ∀ a : H, a • u ∈ R) (hv : ∀ a : H, a • v ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (ou : (f u).order = -2) (ov : (f v).order = -3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (src : v^2 + algebraMap L U V.a₁*u*v + algebraMap L U V.a₃*v =
      u^3 + algebraMap L U V.a₂*u^2 + algebraMap L U V.a₄*u + algebraMap L U V.a₆)

    (h₁ : V.a₁ ∈ K) (h₂ : V.a₂ ∈ K) (h₃ : V.a₃ ∈ K)
    (cu : ∀ n, (f u).coeff n ∈ K) (cv : ∀ n, (f v).coeff n ∈ K)
    (shift : ∀ a : H, a ≠ 1 → ∃ i j : L, i ∈ K ∧ j ∈ K ∧
      chordEquations (V.map (algebraMap L U)) u v (algebraMap L U i) (algebraMap L U j)
        (a • u) (a • v)) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  let S := R ⊓ (FixedPoints.intermediateField (F := L) (E := U) H).toSubalgebra
  have hs : ∀ z ∈ S, (∀ i : ℤ, i < 0 → (f z).coeff i = 0) →
      ∃ b : L, z = algebraMap L U b := fun z hz => regular z hz.1 hz.2
  have hn := trace_no_simple W f S hs x y hx hy ox oy h
  have reg := trace_translation V f u v ou ov src shift
  have field : ∀ a : H, ∀ n, (f (a • u)).coeff n ∈ K ∧ (f (a • v)).coeff n ∈ K := by
    refine trace_orbit_rational K (traceLaurentMap K).fieldRange ?_ f
      (V.map (algebraMap L U)) (trace_constant_mem K f h₁) (trace_constant_mem K f h₂)
      (trace_constant_mem K f h₃) u v ((traceLaurentMap_mem_iff K _).mpr cu)
      ((traceLaurentMap_mem_iff K _).mpr cv) ?_
    · rintro _ ⟨w,rfl⟩
      exact traceLaurentMap_coeff_mem K w
    · intro a ha
      obtain ⟨i,j,hi,hj,he⟩ := shift a ha
      exact ⟨_,_,trace_constant_mem K f hi,trace_constant_mem K f hj,trace_ne_constant f ou i,he⟩
  
  
  obtain ⟨oX,cX,hX⟩ := trace_orbit_expansion K H f u 2 (by decide) ou
    (fun a ha => (reg a ha).1) (fun a n => (field a n).1)
  obtain ⟨oY,cY,hY⟩ := trace_orbit_expansion K H f v 3 (by decide) ov
    (fun a ha => (reg a ha).2) (fun a n => (field a n).2)
  refine trace_local_simple K W f S.toSubmodule hn x y _ _ hx hy
    (trace_mem_invariantPart H R.toSubmodule u hu) (trace_mem_invariantPart H R.toSubmodule v hv)
    ox oy oX oY
    (leading_map f W x y ox oy h) ?_ h hX hY
  change (f (∑ a : H, a • v)).coeff (-3) = (f v).coeff (-3) at cY
  change (f (∑ a : H, a • u)).coeff (-2) = (f u).coeff (-2) at cX
  rw [cY,cX]
  exact leading_map f V u v ou ov src

end Q484.Crystal

