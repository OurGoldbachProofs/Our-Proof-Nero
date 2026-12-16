import Q484.Crystal.GraphExtension
import Q484.Crystal.TwoCharts

namespace Q484.Crystal
open MvPolynomial

theorem graph_charts {k B : Type*} [Field k] [DecidableEq k] [Infinite k] [IsAlgClosed k]
    [CommRing B] (s : B →+* k) (W : WeierstrassCurve B) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (unique : ∃! F : AddMonoid.End (W.map s).toAffine.Point, ∀ x y,
      onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y →
        F x = y) :
    let E := (W.map s).toAffine
    let D := {x | x ∈ affineOpen E ∧
      ∀ i, eval (affineCoords E x) (MvPolynomial.map s (Q i)) ≠ 0}
    Dᶜ.Finite ∧ ∃ F : AddMonoid.End E.Point,
      (∀ x ∈ D, onGraph E (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x (F x)) ∧
      ∃ t ∈ D, ∀ x, x ∈ D ∨ x+t ∈ D := by
  intro E D
  letI : Infinite E.Point := infinite_affine_points E
  have hn : D.Nonempty := by
    by_contra h
    have vac (F : AddMonoid.End E.Point) : ∀ x y,
        onGraph E (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x y → F x = y :=
      fun x _ hx => (h ⟨x,hx.1,hx.2.1⟩).elim
    have bad := unique.unique (vac (AddMonoidHom.id _)) (vac 0)
    obtain ⟨x,hx⟩ := exists_ne (0 : E.Point)
    exact hx (DFunLike.congr_fun bad x)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨U,hU,u,hu⟩ := specialized_partial_map s W P Q eq
    (fun i => ⟨a,ha.1,ha.2 i⟩)
  have heq : U = D := Set.ext fun z => (hu z).1
  subst U
  obtain ⟨F,hF,_⟩ := unique
  have hg (x) (hx : x ∈ D) : onGraph E (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) x (u x) := ⟨hx.1,hx.2,(hu x).2 hx⟩
  have agree : ∀ x ∈ D, F x = u x := fun x hx => hF _ _ (hg x hx)
  obtain ⟨t,ht,hc,_⟩ := two_chart_extension D hU u F agree
  exact ⟨hU,F,fun x hx => by rw [agree x hx]; exact hg x hx,t,ht,hc⟩

end Q484.Crystal
