import Q484.Curve.StollDVR

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
noncomputable section
variable {k : Type} [Field k] (C : Over (Spec (.of k))) [IsIntegral C.left]
local notation "Pts" => (fieldSource k ⟶ C)
local notation "F" => C.left.functionField

def stollHyperplane {I : Type} [Fintype I] [DecidableEq I] [Algebra k F]
    (w : I → F) : ((I → k) →ₗ[k] k) →ₗ[k] F where
  toFun l := ∑ i, algebraMap k F (l (Pi.single i 1)) * w i
  map_add' l m := by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a l := by simp [Algebra.smul_def, Finset.mul_sum,mul_assoc]

theorem stoll_linear_eval {I : Type} [Fintype I] [DecidableEq I]
    (l : (I → k) →ₗ[k] k) (v : I → k) :
    ∑ i, l (Pi.single i 1) * v i = l v := by
  have e : ∑ i, v i • (Pi.single i 1 : I → k) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv => rhs; rw [← e,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

set_option maxHeartbeats 1200000 in
theorem stoll_projective_divisor {I : Type} [Fintype I] [Algebra k F]
    [∀ x : Pts, IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : Pts, Algebra k (stollStalk C x)]
    [∀ x : Pts, IsScalarTower k (stollStalk C x) F]
    (π : ∀ x : Pts, stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (res : ∀ x : Pts, stollStalk C x →ₐ[k] k) (param : ∀ x, res x (π x) = 0)
    (principal : Fˣ → Pts →₀ ℤ)
    (productFormula : ∀ r, stollDegree (principal r) = 0)
    (mul : ∀ a b, principal (a * b) = principal a + principal b)
    (normalized : ∀ x (u : (stollStalk C x)ˣ) (n : ℕ) (r : Fˣ),
      r.val = algebraMap (stollStalk C x) F (u.val * π x ^ n) → principal r x = n)
    (w : I → F) (v : Pts → I → k) (nonzero : ∀ x, v x ≠ 0)
    (chart : ∀ x i, v x i ≠ 0 → w i ≠ 0 ∧ ∀ j, ∃ u : stollStalk C x,
      algebraMap (stollStalk C x) F u = w j / w i ∧ res x u = v x j / v x i) :
    ∃ D : Pts →₀ ℤ, (∀ x, ∃ i, v x i ≠ 0 ∧ ∃ h : w i ≠ 0,
      D x = principal (Units.mk0 (w i) h)⁻¹ x) ∧
    ∀ l : (I → k) →ₗ[k] k, (∃ x, l (v x) ≠ 0) →
      ∃ E : Pts →₀ ℕ, (∀ x, E x ≠ 0 ↔ l (v x) = 0) ∧
        ∑ x ∈ E.support, E x = (stollDegree D).toNat := by
  classical
  have ex (x : Pts) : ∃ i, v x i ≠ 0 := by
    by_contra! h
    exact nonzero x (funext h)
  choose i hi using ex
  let t (j : I) : Fˣ := if h : w j ≠ 0 then (Units.mk0 (w j) h)⁻¹ else 1
  let frame (x : Pts) := t (i x)
  have ft (x : Pts) : frame x = (Units.mk0 (w (i x)) (chart x _ (hi x)).1)⁻¹ := by
    simp only [frame,t,dif_pos (chart x _ (hi x)).1]
  let D : Pts →₀ ℤ := Finsupp.onFinset
    (Finset.univ.biUnion fun j => (principal (t j)).support)
    (fun x => principal (frame x) x)
    (fun x h => Finset.mem_biUnion.mpr ⟨i x,Finset.mem_univ _,Finsupp.mem_support_iff.mpr h⟩)
  refine ⟨D,fun x => ⟨i x,hi x,(chart x _ (hi x)).1,?_⟩,?_⟩
  · change principal (frame x) x = _
    rw [ft]
  choose u hu hv using fun x => (chart x _ (hi x)).2
  let germ (x : Pts) (l : (I → k) →ₗ[k] k) : stollStalk C x :=
    ∑ j, algebraMap k (stollStalk C x) (l (Pi.single j 1)) * u x j
  let v' (x : Pts) := (v x (i x))⁻¹ • v x
  have h := stoll_dvr_divisor C π irr (fun x => (res x).toRingHom) param D principal
    productFormula mul normalized frame (fun _ => rfl) (stollHyperplane C w) v' germ
  have glue (x : Pts) (l : (I → k) →ₗ[k] k) :
      algebraMap (stollStalk C x) F (germ x l) = (frame x).val * stollHyperplane C w l := by
    rw [ft]
    change _ = (w (i x))⁻¹ * ∑ j, algebraMap k F (l (Pi.single j 1)) * w j
    unfold germ
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,hu,← IsScalarTower.algebraMap_apply k (stollStalk C x) F,div_eq_mul_inv]
    ring
  have val (x : Pts) (l : (I → k) →ₗ[k] k) : res x (germ x l) = l (v' x) := by
    unfold germ
    rw [map_sum,← stoll_linear_eval]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,AlgHom.commutes,hv,Algebra.algebraMap_self_apply]
    change _ = _ * ((v x (i x))⁻¹ * v x j)
    rw [div_eq_mul_inv,mul_comm (v x j)]
  intro l hl
  have e (x : Pts) : l (v' x) = 0 ↔ l (v x) = 0 := by
    simp [v',map_smul,hi x]
  obtain ⟨x,hx⟩ := hl
  obtain ⟨E,hE,hd⟩ := h glue val l ⟨x,mt (e x).mp hx⟩
  exact ⟨E,fun y => (hE y).trans (e y),hd⟩

end
end Q484.Curve
