import Q484.Crystal.IterEncoding
import Q484.Crystal.WordChord
import Q484.Crystal.Accumulator
import Q484.Crystal.UniversalCertificate

namespace Q484.Crystal
open MvPolynomial

variable {B k : Type*} [CommRing B] [Field k] [DecidableEq k] {n : ℕ}

def wordLaw (E : WeierstrassCurve.Affine k) (P Q : Bool → MvPolynomial Bool k)
    (u : Fin n → Fin 3 × Bool) : Prop :=
  ∀ x : Fin 3 → E.Point, onGraph E P Q (x 0) (x 1) → onGraph E P Q (x 1) (x 2) →
    (∑ i, if (u i).2 then -x (u i).1 else x (u i).1) = 0

private theorem three_affine {E : WeierstrassCurve.Affine k}
    {P Q : Bool → MvPolynomial Bool k} {x : Fin 3 → E.Point}
    (h : onGraph E P Q (x 0) (x 1)) (g : onGraph E P Q (x 1) (x 2)) :
    ∀ i, x i ∈ affineOpen E := by
  intro i
  fin_cases i
  · exact h.1
  · exact g.1
  · exact g.2.2.1

theorem valid_word_iff [IsAlgClosed k] [Infinite k] (s : B →+* k) (W : WeierstrassCurve B)
    [(W.map s).toAffine.IsElliptic] (P Q : Bool → MvPolynomial Bool B)
    (u : Fin n → Fin 3 × Bool) :
    validOn s (Sum.elim (iterEquations W P Q n) (wordChord W u))
      (iterDomain Q n * wordDomain (B := B) u)
      (fun j : Bool => X (Sum.inr (Fin.last n),j) - X (Sum.inr 0,j)) ↔
    wordLaw (W.map s).toAffine (MvPolynomial.map s ∘ P) (MvPolynomial.map s ∘ Q) u := by
  let E := (W.map s).toAffine
  constructor
  · intro valid x h g
    let b := fun i => if (u i).2 then -x (u i).1 else x (u i).1
    obtain ⟨a,ha,step,ne⟩ := affine_accumulator E b
    let z : (Fin 3 ⊕ Fin (n+1)) × Bool → k := fun t =>
      affineCoords E (Sum.elim x a t.1) t.2
    have hi := (iterEncoding_iff s W P Q n z).mpr
      ⟨x,a,h,g,ha,fun _ _ => rfl,fun _ _ => rfl⟩
    have hc := (wordChord_iff s W u z x a (three_affine h g) ha
      (fun _ _ => rfl) (fun _ _ => rfl)).mpr (fun i => ⟨step i,ne i⟩)
    have endpt : a (Fin.last n) = a 0 := by
      apply affineCoords_inj E (ha _) (ha _)
      funext j
      have hj := valid z (by
        rintro (i | i)
        · exact hi.1 i
        · exact hc.1 i) (by rw [map_mul,map_mul]; exact mul_ne_zero hi.2 hc.2) j
      simp only [map_sub,map_X,eval_X,sub_eq_zero] at hj
      exact hj
    apply add_left_cancel (a := a 0)
    rw [add_zero]
    exact (accumulator_sum b a step).trans endpt
  · intro law z eq hd
    rw [map_mul,map_mul,mul_ne_zero_iff] at hd
    obtain ⟨x,a,h,g,ha,ex,ea⟩ := (iterEncoding_iff s W P Q n z).mp
      ⟨fun i => eq (.inl i),hd.1⟩
    have hc := (wordChord_iff s W u z x a (three_affine h g) ha ex ea).mp
      ⟨fun i => eq (.inr i),hd.2⟩
    have he := accumulator_sum (fun i => if (u i).2 then -x (u i).1 else x (u i).1)
      a (fun i => (hc i).1)
    rw [law x h g,add_zero] at he
    intro j
    simp only [map_sub,map_X,eval_X,sub_eq_zero]
    rw [← ea,← ea,he]

end Q484.Crystal
