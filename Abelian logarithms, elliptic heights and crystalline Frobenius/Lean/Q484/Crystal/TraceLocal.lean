import Q484.Crystal.TraceLaurentField
import Q484.Crystal.TraceFiltration
import Q484.Crystal.TraceDescent

namespace Q484.Crystal
open WeierstrassCurve IntermediateField Module

variable {L U : Type*} [Field L] [Field U] [Algebra L U]

noncomputable def localCoeff (f : U →ₐ[L] LaurentSeries L) (n : ℤ) : U →ₗ[L] L where
  toFun x := (f x).coeff n
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [Algebra.smul_def,map_mul,f.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply,HahnSeries.coeff_single_mul,sub_zero]; rfl

private theorem trace_local_order (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)
    (u : U) (n : ℕ) (hn : 0 < n) (hu : u ∈ R) (ho : (f u).order = -(n : ℤ)) :
    u ∈ traceFiltration R (localCoeff f) n ∧ localCoeff f (-(n : ℤ)) u ≠ 0 := by
  refine ⟨⟨hu,fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩,?_⟩
  change (f u).coeff (-(n : ℤ)) ≠ 0
  rw [← ho]
  apply HahnSeries.coeff_order_eq_zero.not.mpr
  intro h
  rw [h,HahnSeries.order_zero] at ho
  omega

theorem trace_local_simple
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)
    (simple : ∀ u ∈ traceFiltration R (localCoeff f) 1, ∃ b : L, u = algebraMap L U b)
    (x y X Y : U) (hx : x ∈ R) (hy : y ∈ R) (hX : X ∈ R) (hY : Y ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (oX : (f X).order = -2) (oY : (f Y).order = -3)
    (old : (f y).coeff (-3) ^ 2 = (f x).coeff (-2) ^ 3)
    (new : (f Y).coeff (-3) ^ 2 = (f X).coeff (-2) ^ 3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (cx : ∀ n, (f X).coeff n ∈ K) (cy : ∀ n, (f Y).coeff n ∈ K) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  obtain ⟨hx',nx⟩ := trace_local_order f R x 2 (by decide) hx ox
  obtain ⟨hy',ny⟩ := trace_local_order f R y 3 (by decide) hy oy
  obtain ⟨hX',nX⟩ := trace_local_order f R X 2 (by decide) hX oX
  obtain ⟨hY',nY⟩ := trace_local_order f R Y 3 (by decide) hY oY
  have eq (j : Fin 5) : f (![X*Y,-X^2,Y,-X,-1] j) =
      ![f X*f Y,-(f X)^2,f Y,-f X,-1] j := by fin_cases j <;> simp
  refine trace_descent K W (traceFiltration R (localCoeff f)) (localCoeff f (-2))
    (localCoeff f (-3)) simple
    (trace_drop R _ 1) (trace_drop R _ 2) x y X Y hx' hy' hX' hY' nx ny nX nY old new h
    (fun i => localCoeff f (jetDegree i)) ?_ ?_ ?_ ?_
  · intro i
    change jet i (f (X^3-Y^2)) ∈ K
    rw [map_sub,map_pow,map_pow]
    exact trace_jet_rhs_mem K _ _ cx cy i
  · intro i j
    change jet i (f _) ∈ K
    rw [eq]
    exact trace_jet_vector_mem K _ _ cx cy i j
  · intro i j hij
    change jet i (f _) = 0
    rw [eq]
    exact traceLaurent_upper _ _ oX oY i j hij
  · intro i
    change jet i (f _) ≠ 0
    rw [eq]
    exact traceLaurent_diag _ _ oX oY i

theorem trace_local {H : Type*} [Group H] [Finite H]
    [MulSemiringAction H U] [SMulCommClass H L U] [FaithfulSMul H U]
    (K : Subfield L) (W : WeierstrassCurve L) [W.IsElliptic]
    (f : U →ₐ[L] LaurentSeries L) (R : Submodule L U)
    (invariant : ∀ u ∈ R, ∀ h : H, h • u = u)
    (degree : ∀ u ∈ R, (∀ i : ℤ, i < -1 → (f u).coeff i = 0) →
      (¬ ∃ b : L, u = algebraMap L U b) →
      0 < finrank (adjoin L ({u} : Set U)) U ∧
      finrank (adjoin L ({u} : Set U)) U ≤ Nat.card H)
    (genus : ∀ u : U, adjoin L ({u} : Set U) ≠
      FixedPoints.intermediateField (F := L) (E := U) H)
    (x y X Y : U) (hx : x ∈ R) (hy : y ∈ R) (hX : X ∈ R) (hY : Y ∈ R)
    (ox : (f x).order = -2) (oy : (f y).order = -3)
    (oX : (f X).order = -2) (oY : (f Y).order = -3)
    (old : (f y).coeff (-3) ^ 2 = (f x).coeff (-2) ^ 3)
    (new : (f Y).coeff (-3) ^ 2 = (f X).coeff (-2) ^ 3)
    (h : y^2 + algebraMap L U W.a₁*x*y + algebraMap L U W.a₃*y =
      x^3 + algebraMap L U W.a₂*x^2 + algebraMap L U W.a₄*x + algebraMap L U W.a₆)
    (cx : ∀ n, (f X).coeff n ∈ K) (cy : ∀ n, (f Y).coeff n ∈ K) :
    ∃ (T : WeierstrassCurve K) (_ : T.IsElliptic) (e : VariableChange L),
      e • T.map (algebraMap K L) = W := by
  exact trace_local_simple K W f R (trace_simple_filtration R _ invariant degree genus)
    x y X Y hx hy hX hY ox oy oX oY old new h cx cy

end Q484.Crystal
