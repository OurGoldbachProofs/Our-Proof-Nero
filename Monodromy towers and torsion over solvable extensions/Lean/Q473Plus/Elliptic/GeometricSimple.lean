import Q473.ModelBridge.SimpleOrder
import Q473.Division.PoincareProjection
import Q473.Variety.Exact
import Q473.Variety.Divisibility
import Q473.Main.Uniformisation

noncomputable section
namespace Q473Plus.Elliptic
open CategoryTheory AlgebraicGeometry Q473.Main Q473.Variety Q473.DepthBridge
open Q473.ModelBridge Q473.Division
variable {K : Type} [Field K] [NumberField K]
local notation "L" => AlgebraicClosure K
local notation "T" => CMBasePoint (AlgebraicClosure K)

omit [NumberField K] in
private theorem comp_rep {C A B : AbelianVariety L}
    (f : C.sections T →+ A.sections T) (hf : RepresentedHom C A (𝟙 _) f)
    (g : GroundMap A B) : RepresentedHom C B (𝟙 _) ((g.app T).comp f) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := ground_represented g
  refine ⟨u ≫ v,by rw [Category.assoc,hv,Category.comp_id,hu],?_⟩
  intro x
  rw [AddMonoidHom.comp_apply,ev,eu,Category.assoc]

private theorem division_card_le_scalar {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (r : Y →+ X) (n : ℕ) (hret : ∀ x, r (f x) = n • x)
    [Finite ↥(division Y (n+1))] :
    Nat.card ↥(division X (n+1)) ≤ Nat.card ↥(division Y (n+1)) := by
  let F : ↥(division X (n+1)) → ↥(division Y (n+1)) :=
    fun x => ⟨f x.val, by
      change (n+1) • f x.val = 0
      rw [← map_nsmul, show (n+1) • x.val = 0 from x.property, map_zero]⟩
  apply Nat.card_le_card_of_injective F
  intro x y h
  have same : f x.val = f y.val := congrArg Subtype.val h
  have hx : (n+1) • x.val = 0 := x.property
  have hy : (n+1) • y.val = 0 := y.property
  rw [add_smul, one_smul, ← hret, same, hret] at hx
  rw [add_smul, one_smul] at hy
  exact Subtype.ext (add_left_cancel (hx.trans hy.symm))

private theorem scalar_dim (analytic : GeometricUniformisation)
    (A B : AbelianVariety L) (f : A.sections T →+ B.sections T)
    (r : B.sections T →+ A.sections T) (n : ℕ) (hn : 0 < n)
    (hr : ∀ x, r (f x) = n • x) : A.dim ≤ B.dim := by
  obtain ⟨i,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).2 A
  obtain ⟨j,t,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).2 B
  obtain ⟨hfin,hb⟩ := B.division_card_eq j t (n+1) (Nat.succ_pos n)
  have ha := (A.division_card_eq i e (n+1) (Nat.succ_pos n)).2
  let F := B.closedBaseEquiv.toAddMonoidHom.comp (f.comp A.closedBaseEquiv.symm.toAddMonoidHom)
  let R := A.closedBaseEquiv.toAddMonoidHom.comp (r.comp B.closedBaseEquiv.symm.toAddMonoidHom)
  have h : ∀ x, R (F x) = n • x := by
    intro x
    change A.closedBaseEquiv (r (B.closedBaseEquiv.symm
      (B.closedBaseEquiv (f (A.closedBaseEquiv.symm x))))) = _
    rw [AddEquiv.symm_apply_apply,hr,map_nsmul,AddEquiv.apply_symm_apply]
  have le := division_card_le_scalar F R n h
  rw [ha,hb] at le
  have := (Nat.pow_le_pow_iff_right (show 1 < n+1 by omega)).mp le
  omega

theorem simple_of_integer_ends (analytic : GeometricUniformisation)
    (poincare : PoincareDecomposition) (A : AbelianVariety L) (hd : 0 < A.dim)
    (ends : ∀ g : GroundMap A A, ∃ z : ℤ, ∀ x, g.app T x = z • x) :
    SimpleOverClosure A := by
  classical
  obtain ⟨s,hs,hfin⟩ := poincare A
  obtain ⟨n,proj,hn,hsum,_⟩ := s.projection_exists hs
  refine ⟨hd,?_⟩
  intro C hc f hf
  have vanish (b : s.I) (i : Fin (s.count b)) (x : C.sections T) :
      (s.inc b i).app T ((proj b i).app T (f x)) = 0 := by
    by_cases h : A.dim ≤ (s.B b).dim
    · have hz := (s.simple b).2 C (hc.trans_le h) _ (comp_rep f hf (proj b i))
      have he : (proj b i).app T (f x) = 0 := DFunLike.congr_fun hz x
      rw [he,map_zero]
    obtain ⟨z,hz⟩ := ends ((s.inc b i).comp (proj b i))
    change ∀ y, (s.inc b i).app T ((proj b i).app T y) = z • y at hz
    cases z with
    | ofNat m =>
      cases m with
      | zero => simpa using hz (f x)
      | succ m =>
        exact (h (scalar_dim analytic A (s.B b) ((proj b i).app T)
          ((s.inc b i).app T) (m+1) (Nat.succ_pos m) (fun y => by
            simpa [add_smul] using hz y))).elim
    | negSucc m =>
      apply False.elim
      apply h
      apply scalar_dim analytic A (s.B b) ((proj b i).app T)
        (-((s.inc b i).app T)) (m+1) (Nat.succ_pos m)
      intro y
      rw [AddMonoidHom.neg_apply,hz,Int.negSucc_eq,neg_smul,neg_neg]
      simp [add_smul]
  obtain ⟨j,t,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).2 C
  apply AddMonoidHom.ext
  intro x
  obtain ⟨y,hy⟩ := C.closedBase_divisible_of_uniformisation j t n hn x
  change n • y = x at hy
  have eq := congrArg (fun g : GroundMap A A => g.app T (f y)) hsum
  change (∑ b, ∑ i, (s.inc b i).app T ((proj b i).app T (f y))) = n • f y at eq
  change f x = 0
  rw [← hy,map_nsmul,← eq]
  exact Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun i _ => vanish b i y))

theorem simple_of_end_ring (analytic : GeometricUniformisation)
    (poincare : PoincareDecomposition) (A : AbelianVariety L) (hd : 0 < A.dim)
    (e : simpleOrder A ≃+* ℤ) : SimpleOverClosure A := by
  apply simple_of_integer_ends analytic poincare A hd
  intro g
  let r : simpleOrder A := ⟨g.app T,g,rfl⟩
  refine ⟨e r,?_⟩
  have h : r = e r • (1 : simpleOrder A) := by
    apply e.injective
    rw [map_zsmul,map_one,zsmul_eq_mul,Int.cast_id,mul_one]
  intro x
  have hx := congrArg (fun u : simpleOrder A => u.val x) h
  exact hx

end Q473Plus.Elliptic


