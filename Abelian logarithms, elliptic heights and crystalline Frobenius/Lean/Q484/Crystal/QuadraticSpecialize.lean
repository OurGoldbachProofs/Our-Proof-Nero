import Q484.Crystal.UniversalPair
import Q484.Crystal.QuadraticWord
import Q484.Crystal.QuadraticClosure
import Q484.Crystal.WordLaw
import Q484.Crystal.GraphKernel
import Q484.Crystal.GraphCharts
import Q484.Crystal.GraphSpread
import Q484.Crystal.GraphNonvertical
import Q484.Crystal.PointWitness
import Q484.Crystal.JSpread

namespace Q484.Crystal
open Polynomial

universe u
theorem specialize_quadratic (k : Type u) [Field k] [IsAlgClosed k] [Infinite k] [DecidableEq k]
    {B : Type*} {L : Type u} [CommRing B] [Algebra k[X] B] [Algebra.FiniteType k[X] B]
    [Field L] [Infinite L] [DecidableEq L] [IsAlgClosed L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L]
    (g : B →ₐ[k[X]] L) (W : WeierstrassCurve B) [W.IsElliptic]
    (P Q : Bool → MvPolynomial Bool B)
    (F : AddMonoid.End (W.map g.toRingHom).toAffine.Point)
    (acts : ∀ x y, onGraph (W.map g.toRingHom).toAffine
      (MvPolynomial.map g.toRingHom ∘ P) (MvPolynomial.map g.toRingHom ∘ Q) x y → F x = y)
    (b d₀ : ℤ) (rel : ∀ x, F (F x) + b • F x + d₀ • x = 0)
    (hg : Function.Injective g) (hj : (W.map g.toRingHom).j = algebraMap k[X] L X)
    (eq : planeEquation W ∣ planeCleared W (P false) (Q false) (P true) (Q true))
    (p q : Bool → B)
    (hp : W.toAffine.Equation (p false) (p true))
    (hq : W.toAffine.Equation (q false) (q true))
    (dp : ∀ i, IsUnit (MvPolynomial.eval p (Q i)))
    (dq : ∀ i, IsUnit (MvPolynomial.eval q (Q i)))
    (d : IsUnit (MvPolynomial.eval p (P false) * MvPolynomial.eval q (Q false) -
      MvPolynomial.eval q (P false) * MvPolynomial.eval p (Q false))) :
    ∃ f : k[X], f ≠ 0 ∧ ∀ j : k, f.eval j ≠ 0 →
      ∃ s : B →+* k, (∀ r : k[X], s (algebraMap k[X] B r) = r.eval j) ∧
        (W.map s).j = j ∧ ∃ G : AddMonoid.End (W.map s).toAffine.Point,
          (∀ᶠ x in Filter.cofinite, onGraph (W.map s).toAffine
            (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) x (G x)) ∧
          G^2 + (b : AddMonoid.End _) * G + (d₀ : AddMonoid.End _) = 0 := by
  obtain ⟨n,w,hw⟩ := quadratic_word.{u} b d₀
  have chord := (valid_chord_iff g.toRingHom W P Q).mpr (generic_graph_law _ _ _ F acts)
  have word : wordLaw (W.map g.toRingHom).toAffine (MvPolynomial.map g.toRingHom ∘ P)
      (MvPolynomial.map g.toRingHom ∘ Q) w := by
    intro x hx hy
    rw [hw x, ← acts _ _ hy, ← acts _ _ hx]
    exact rel _
  have certificate := (valid_word_iff g.toRingHom W P Q w).mpr word
  obtain ⟨f,hf,h⟩ := spread_pair k g _ _ _ chord _ _ _ certificate
  refine ⟨f,hf,fun j hj' => ?_⟩
  obtain ⟨s,hs,law₁,law₂⟩ := h j hj'
  have law := (valid_chord_iff s W P Q).mp law₁
  have valid := (valid_word_iff s W P Q w).mp law₂
  refine ⟨s,hs,j_spread g hg W hj s j hs,?_⟩
  obtain ⟨nz,a,ha,c,hc,hda,hdc,hne⟩ := point_witness s W P Q p q hp hq dp dq d
  obtain ⟨U,_,u,hu⟩ := specialized_partial_map s W P Q eq nz
  have ga : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) a (u a) := ⟨ha,hda,(hu a).2 ((hu a).1.mpr ⟨ha,hda⟩)⟩
  have gc : onGraph (W.map s).toAffine (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) c (u c) := ⟨hc,hdc,(hu c).2 ((hu c).1.mpr ⟨hc,hdc⟩)⟩
  have ext := extend_nonvertical_graph s W P Q eq law ga gc (by
    rw [ga.2.2.2 false,gc.2.2.2 false]
    exact hne)
  obtain ⟨hd,G,gg,_⟩ := graph_charts s W P Q eq ext
  let E := (W.map s).toAffine
  let : Infinite E.Point := infinite_affine_points E
  have good : ∀ᶠ x in Filter.cofinite, onGraph E (MvPolynomial.map s ∘ P)
      (MvPolynomial.map s ∘ Q) x (G x) := hd.subset (fun x hx hdx => hx (gg x hdx))
  refine ⟨G,good,quadratic_closure G b d₀ ?_⟩
  filter_upwards [graph_twice_cofinite E _ _ G good] with x hx
  have hh := valid ![x,G x,G (G x)] hx.1 hx.2
  rw [hw] at hh
  exact hh

end Q484.Crystal

