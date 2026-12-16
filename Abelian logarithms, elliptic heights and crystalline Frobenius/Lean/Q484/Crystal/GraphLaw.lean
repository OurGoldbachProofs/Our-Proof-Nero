import Q484.Crystal.GraphEncoding
import Q484.Crystal.ChordEncoding
import Q484.Crystal.UniversalCertificate

namespace Q484.Crystal
open MvPolynomial
noncomputable section

variable {B k : Type*} [CommRing B] [Field k] [DecidableEq k]

def chordDomain (Q : Bool → MvPolynomial Bool B) : MvPolynomial (Bool × Fin 3 × Bool) B :=
  graphDenominator Q * (X (false,0,false) - X (false,1,false)) *
    (X (true,0,false) - X (true,1,false))

def graphLaw (E : WeierstrassCurve.Affine k) (P Q : Bool → MvPolynomial Bool k) : Prop :=
  ∀ x y : Fin 3 → E.Point, (∀ j, onGraph E P Q (x j) (y j)) →
    affineCoords E (x 0) false ≠ affineCoords E (x 1) false →
    affineCoords E (y 0) false ≠ affineCoords E (y 1) false →
    x 0 + x 1 = x 2 → y 0 + y 1 = y 2

theorem valid_chord_iff (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B) :
    validOn s (Sum.elim (graphEquations W P Q) (chordPolynomial W false))
      (chordDomain Q) (chordPolynomial W true) ↔
    graphLaw (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) := by
  let E := (W.map s).toAffine
  constructor
  · intro law x y hg hx hy he
    let z : Bool × Fin 3 × Bool → k := fun t =>
      if t.1 then affineCoords E (y t.2.1) t.2.2 else affineCoords E (x t.2.1) t.2.2
    have enc := (graphEncoding_iff s W P Q z).mpr ⟨x,y,fun j => ⟨hg j,rfl,rfl⟩⟩
    have chord := (affine_chord_iff E _ _ _ (hg 0).1 (hg 1).1 (hg 2).1 hx).mp he
    have source := (chordPolynomial_iff W s z false).mpr chord
    apply (affine_chord_iff E _ _ _ (hg 0).2.2.1 (hg 1).2.2.1 (hg 2).2.2.1 hy).mpr
    apply (chordPolynomial_iff W s z true).mp
    apply law z
    · rintro (i | i)
      · exact enc.1 i
      · exact source i
    · simp only [chordDomain,map_mul,map_sub,map_X,eval_X]
      exact mul_ne_zero (mul_ne_zero enc.2 (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hy)
  · intro law z eq hd
    simp only [chordDomain,map_mul,map_sub,map_X,eval_X,mul_ne_zero_iff,sub_ne_zero] at hd
    obtain ⟨x,y,h⟩ := (graphEncoding_iff s W P Q z).mp
      ⟨fun i => eq (.inl i),hd.1.1⟩
    have hx : affineCoords E (x 0) false ≠ affineCoords E (x 1) false := by
      rw [(h 0).2.1,(h 1).2.1]
      exact hd.1.2
    have hy : affineCoords E (y 0) false ≠ affineCoords E (y 1) false := by
      rw [(h 0).2.2,(h 1).2.2]
      exact hd.2
    have he : x 0 + x 1 = x 2 := by
      apply (affine_chord_iff E _ _ _ (h 0).1.1 (h 1).1.1 (h 2).1.1 hx).mpr
      rw [(h 0).2.1,(h 1).2.1,(h 2).2.1]
      exact (chordPolynomial_iff W s z false).mp (fun i => eq (.inr i))
    have out := (affine_chord_iff E _ _ _ (h 0).1.2.2.1 (h 1).1.2.2.1
      (h 2).1.2.2.1 hy).mp (law x y (fun j => (h j).1) hx hy he)
    rw [(h 0).2.2,(h 1).2.2,(h 2).2.2] at out
    exact (chordPolynomial_iff W s z true).mpr out

end
end Q484.Crystal
