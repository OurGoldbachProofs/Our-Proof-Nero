import Q484.Crystal.TraceCompare
import Q484.Crystal.TraceTriangular
import Q484.Crystal.TraceJet

namespace Q484.Crystal
open WeierstrassCurve

theorem trace_descent {L U : Type*} [Field L] [Field U] [Algebra L U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (D : ℕ → Submodule L U) (c₂ c₃ : U →ₗ[L] L)
    (simple : ∀ u ∈ D 1, ∃ b : L, u = algebraMap L U b)
    (drop₂ : ∀ u ∈ D 2, c₂ u = 0 → u ∈ D 1)
    (drop₃ : ∀ u ∈ D 3, c₃ u = 0 → u ∈ D 2)
    (x y X Y : U) (hx : x ∈ D 2) (hy : y ∈ D 3) (hX : X ∈ D 2) (hY : Y ∈ D 3)
    (nx : c₂ x ≠ 0) (ny : c₃ y ≠ 0) (nX : c₂ X ≠ 0) (nY : c₃ Y ≠ 0)
    (old : (c₃ y)^2 = (c₂ x)^3) (new : (c₃ Y)^2 = (c₂ X)^3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (jet : Fin 5 → U →ₗ[L] L)
    (hz : ∀ i, jet i (X^3 - Y^2) ∈ K)
    (hv : ∀ i j, jet i (![X*Y,-X^2,Y,-X,-1] j) ∈ K)
    (upper : ∀ i j, i < j → jet i (![X*Y,-X^2,Y,-X,-1] j) = 0)
    (diag : ∀ i, jet i (![X*Y,-X^2,Y,-X,-1] i) ≠ 0) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  obtain ⟨a,b,c,d,e,ha,hc,hca,eqX,eqY⟩ :=
    trace_compare D c₂ c₃ simple drop₂ drop₃ x y X Y hx hy hX hY nx ny nX nY old new
  obtain ⟨v,eq⟩ := trace_triangular W a b c d e ha hc hca x y X Y eqX eqY h
  let f : Fin 5 → U := ![X*Y,-X^2,Y,-X,-1]
  let r : Fin 5 → L := ![(v • W).a₁,(v • W).a₂,(v • W).a₃,(v • W).a₄,(v • W).a₆]
  have hr : ∑ i, r i • f i = X^3 - Y^2 := by
    simp [Fin.sum_univ_succ,f,r,Algebra.smul_def]
    linear_combination eq
  have mem := trace_jet K f _ r hr jet hz hv upper diag
  let s (i : Fin 5) : K := ⟨r i,mem i⟩
  let T : WeierstrassCurve K := ⟨s 0,s 1,s 2,s 3,s 4⟩
  have ht : T.map (algebraMap K L) = v • W := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨T,⟨isUnit_iff_ne_zero.mpr ?_⟩,v⁻¹,by rw [ht,inv_smul_smul]⟩
  intro he
  apply (v • W).isUnit_Δ.ne_zero
  rw [← ht,map_Δ,he,map_zero]

end Q484.Crystal
