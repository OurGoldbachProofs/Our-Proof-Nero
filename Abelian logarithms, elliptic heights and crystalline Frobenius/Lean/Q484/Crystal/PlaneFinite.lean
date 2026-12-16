import Q484.Crystal.PlaneNorm

namespace Q484.Crystal
open Polynomial

variable {k G : Type*} [Field k]

/-- A fixed x has at most two y values even in characteristic two. -/
theorem plane_finite_fibre (h f : k[X]) (x : k) :
    {y : k | y^2 + h.eval x * y = f.eval x}.Finite := by
  by_cases e : ∃ y : k, y^2 + h.eval x * y = f.eval x
  · obtain ⟨y,hy⟩ := e
    apply (Set.finite_singleton (-h.eval x - y) |>.insert y).subset
    intro z hz
    change z^2 + h.eval x * z = f.eval x at hz
    have hm : (z-y) * (z - (-h.eval x - y)) = 0 := by
      linear_combination hz - hy
    exact (mul_eq_zero.mp hm).imp sub_eq_zero.mp sub_eq_zero.mp
  · exact Set.finite_empty.subset (fun y hy => False.elim (e ⟨y,hy⟩))

theorem plane_finite_bad (U : Set G) (c : G → Bool → k) (hc : Set.InjOn c U)
    (h f A B : k[X]) (hh : h.natDegree ≤ 1) (hf : f.natDegree = 3)
    (nz : A ≠ 0 ∨ B ≠ 0)
    (curve : ∀ z ∈ U, c z true ^ 2 + h.eval (c z false) * c z true = f.eval (c z false)) :
    {z | z ∈ U ∧ A.eval (c z false) + B.eval (c z false) * c z true = 0}.Finite := by
  classical
  let roots : Set k := ↑(planeNorm h f A B).roots.toFinset
  have hr : roots.Finite := Finset.finite_toSet _
  let pairs := ⋃ x ∈ roots, (fun y : k => (x,y)) '' {y : k | y^2 + h.eval x * y = f.eval x}
  have hp : pairs.Finite := hr.biUnion fun x _ => (plane_finite_fibre h f x).image _
  let coords := fun z : G => (c z false,c z true)
  apply Set.Finite.of_finite_image (f := coords)
  · apply hp.subset
    rintro _ ⟨z,⟨hz,he⟩,rfl⟩
    have hx : c z false ∈ roots := Multiset.mem_toFinset.mpr
      ((mem_roots (planeNorm_ne_zero h f A B hh hf nz)).mpr
        (planeNorm_eval_zero h f A B _ _ (curve z hz) he))
    exact Set.mem_iUnion₂.mpr ⟨c z false,hx,c z true,curve z hz,rfl⟩
  · intro z hz w hw eq
    apply hc hz.1 hw.1
    funext i
    cases i
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq

theorem plane_cofinite_denominators (U : Set G) (hU : Uᶜ.Finite)
    (c : G → Bool → k) (hc : Set.InjOn c U)
    (h f : k[X]) (hh : h.natDegree ≤ 1) (hf : f.natDegree = 3)
    (curve : ∀ z ∈ U, c z true ^ 2 + h.eval (c z false) * c z true = f.eval (c z false))
    (Q : Bool → MvPolynomial Bool k)
    (normal : ∀ i, ∃ A B : k[X], (A ≠ 0 ∨ B ≠ 0) ∧
      ∀ z ∈ U, MvPolynomial.eval (c z) (Q i) =
        A.eval (c z false) + B.eval (c z false) * c z true) :
    {z | ¬ (z ∈ U ∧ ∀ i, MvPolynomial.eval (c z) (Q i) ≠ 0)}.Finite := by
  have bad (i : Bool) : {z | z ∈ U ∧ MvPolynomial.eval (c z) (Q i) = 0}.Finite := by
    obtain ⟨A,B,nz,he⟩ := normal i
    apply (plane_finite_bad U c hc h f A B hh hf nz curve).subset
    exact fun z hz => ⟨hz.1,(he z hz.1).symm.trans hz.2⟩
  apply (hU.union (Set.finite_iUnion bad)).subset
  intro z hz
  by_cases hu : z ∈ U
  · right
    by_contra hn
    apply hz
    refine ⟨hu,fun i he => hn ?_⟩
    exact Set.mem_iUnion.mpr ⟨i,hu,he⟩
  · exact Or.inl hu

end Q484.Crystal

