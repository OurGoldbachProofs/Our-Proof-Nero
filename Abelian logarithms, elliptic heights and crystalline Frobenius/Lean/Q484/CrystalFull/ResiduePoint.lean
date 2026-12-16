import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull

open WeierstrassCurve WeierstrassCurve.Affine Q484.Crystal Filter MvPolynomial
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
  (g : K ≃+* L) (E : WeierstrassCurve K)

def point_transfer : E.toAffine.Point →+ (E.map g.toRingHom).toAffine.Point := by
  letI : Algebra K L := g.toRingHom.toAlgebra
  exact Point.map (W' := E.toAffine) (Algebra.ofId K L)

theorem point_transfer_some (x y : K) (h : E.toAffine.Nonsingular x y) :
    point_transfer g E (.some x y h) =
      .some (g x) (g y) ((E.toAffine.map_nonsingular g.toRingHom.injective x y).mpr h) := rfl

def point_conjugacy : E.toAffine.Point ≃+ (E.map g.toRingHom).toAffine.Point :=
  AddEquiv.ofBijective (point_transfer g E) (by
    constructor
    · rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
      · rfl
      · rw [point_transfer_some] at he
        rw [show point_transfer g E .zero = .zero from rfl] at he
        contradiction
      · rw [point_transfer_some] at he
        rw [show point_transfer g E .zero = .zero from rfl] at he
        contradiction
      · rw [point_transfer_some,point_transfer_some,Point.some.injEq] at he
        rw [Point.some.injEq]
        exact ⟨g.injective he.1,g.injective he.2⟩
    · rintro (_ | ⟨x,y,h⟩)
      · exact ⟨.zero,rfl⟩
      obtain ⟨u,rfl⟩ := g.surjective x
      obtain ⟨v,rfl⟩ := g.surjective y
      exact ⟨.some u v ((E.toAffine.map_nonsingular g.toRingHom.injective _ _).mp h),rfl⟩)

theorem point_conjugacy_coords (x : E.toAffine.Point) :
    affineCoords (E.map g.toRingHom).toAffine (point_conjugacy g E x) =
      g.toRingHom ∘ affineCoords E.toAffine x := by
  funext i
  cases x with
  | zero =>
    change (0 : L) = g.toRingHom 0
    exact (map_zero _).symm
  | some x y h => cases i <;> rfl

set_option backward.isDefEq.respectTransparency true in
private theorem conjugate_eval (f : K →+* L) (p : Bool → K) (F : MvPolynomial Bool K) :
    f (eval p F) = eval (f ∘ p) (MvPolynomial.map f F) := by
  rw [eval_map,← eval₂_comp]

theorem conjugate_onGraph (P Q : Bool → MvPolynomial Bool K)
    (x y : E.toAffine.Point) (h : onGraph E.toAffine P Q x y) :
    onGraph (E.map g.toRingHom).toAffine
      (fun j => MvPolynomial.map g.toRingHom (P j))
      (fun j => MvPolynomial.map g.toRingHom (Q j))
      (point_conjugacy g E x) (point_conjugacy g E y) := by
  have aff (z : E.toAffine.Point) (hz : z ∈ affineOpen E.toAffine) :
      point_conjugacy g E z ∈ affineOpen (E.map g.toRingHom).toAffine :=
    fun he => hz ((point_conjugacy g E).injective
      (show point_conjugacy g E z = point_conjugacy g E .zero from he))
  refine ⟨aff x h.1, fun j => ?_, aff y h.2.2.1, fun j => ?_⟩
  · rw [point_conjugacy_coords,← conjugate_eval]
    exact fun he => h.2.1 j (g.toRingHom.injective (he.trans (map_zero _).symm))
  · rw [point_conjugacy_coords,point_conjugacy_coords,← conjugate_eval,← conjugate_eval,
      Function.comp_apply,h.2.2.2 j,map_div₀]

variable [E.toAffine.IsElliptic] [(E.map g.toRingHom).toAffine.IsElliptic]

theorem represents_conjugate_strong (T : Bool × Bool → MvPolynomial Bool K)
    (a : AddMonoid.End E.toAffine.Point) (ha : represents E T a) :
    ∃ b : AddMonoid.End (E.map g.toRingHom).toAffine.Point,
      represents (E.map g.toRingHom) (fun j => MvPolynomial.map g.toRingHom (T j)) b ∧
      ∀ x, b (point_conjugacy g E x) = point_conjugacy g E (a x) := by
  let e := point_conjugacy g E
  let b := e.toAddMonoidHom.comp (a.comp e.symm.toAddMonoidHom)
  have hb (x) : b (e x) = e (a x) := by
    change e (a (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨b,?_,hb⟩
  have hf : ∀ᶠ y in cofinite, onGraph E.toAffine (fun j => T (false,j))
      (fun j => T (true,j)) (e.symm y) (a (e.symm y)) := by
    have fin : Set.Finite {x : E.toAffine.Point | ¬ onGraph E.toAffine (fun j => T (false,j)) (fun j => T (true,j)) x (a x)} := ha
    exact fin.preimage (f := ⇑e.symm) e.symm.injective.injOn
  unfold represents
  filter_upwards [hf] with y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [e.symm_apply_apply] at hy
  rw [hb]
  exact conjugate_onGraph g E _ _ _ _ hy

theorem represents_conjugate (T : Bool × Bool → MvPolynomial Bool K)
    (a : AddMonoid.End E.toAffine.Point) (ha : represents E T a) :
    ∃ b : AddMonoid.End (E.map g.toRingHom).toAffine.Point,
      represents (E.map g.toRingHom) (fun j => MvPolynomial.map g.toRingHom (T j)) b := by
  obtain ⟨b,hb,_⟩ := represents_conjugate_strong g E T a ha
  exact ⟨b,hb⟩

theorem represents_conjugate_nonscalar (T : Bool × Bool → MvPolynomial Bool K)
    (a : AddMonoid.End E.toAffine.Point) (ha : represents E T a)
    (ns : ∀ n : ℤ, ∃ x, a x ≠ n • x) :
    ∃ b : AddMonoid.End (E.map g.toRingHom).toAffine.Point,
      represents (E.map g.toRingHom) (fun j => MvPolynomial.map g.toRingHom (T j)) b ∧
      ∀ n : ℤ, ∃ y, b y ≠ n • y := by
  obtain ⟨b,hb,comm⟩ := represents_conjugate_strong g E T a ha
  refine ⟨b,hb,fun n => ?_⟩
  obtain ⟨x,hx⟩ := ns n
  refine ⟨point_conjugacy g E x,fun he => hx ?_⟩
  apply (point_conjugacy g E).injective
  rw [← comm,map_zsmul,he]

end
end Q484.CrystalFull




