import Q484.Crystal.TraceResidueFractions
import Q484.Crystal.TraceResidueCoords
import Q484.Crystal.TraceGeometricLaws

namespace Q484.Crystal
open WeierstrassCurve Filter MvPolynomial

variable {B L k : Type*} [CommRing B] [Field L] [Field k]
    (i : B →+* L) (r : B →+* k) [IsLocalHom r]

def TraceCommonFormula (E V : WeierstrassCurve L)
    (q : E.toAffine.Point → V.toAffine.Point)
    (P Q : Bool → MvPolynomial Bool B) : Prop :=
  ∀ᶠ x in cofinite, x ≠ 0 ∧ q x ≠ 0 ∧ ∀ b,
    eval₂ i (affineCoords E.toAffine x) (Q b) ≠ 0 ∧
    affineCoords V.toAffine (q x) b =
      eval₂ i (affineCoords E.toAffine x) (P b) / eval₂ i (affineCoords E.toAffine x) (Q b)

theorem trace_common_rational [DecidableEq L] (E V : WeierstrassCurve L)
    [E.IsElliptic] [V.IsElliptic] (q : E.toAffine.Point →+ V.toAffine.Point)
    (P Q : Bool → MvPolynomial Bool B) (h : TraceCommonFormula i E V q P Q) :
    TraceRationalMap q := by
  refine ⟨fun b => map i (P b),fun b => map i (Q b),?_⟩
  filter_upwards [h] with x hx
  intro b
  rw [eval_map,eval_map]
  exact ⟨(hx.2.2 b).1,(hx.2.2 b).2.symm⟩

theorem trace_common_reduction (E V : WeierstrassCurve L) (U : WeierstrassCurve k)
    (q : E.toAffine.Point → V.toAffine.Point) (β : U.toAffine.Point → U.toAffine.Point)
    (P Q : Bool → MvPolynomial Bool B) (h : TraceCommonFormula i E V q P Q)
    (hβ : TraceCommonFormula r U U β P Q)
    (red : E.toAffine.Point → U.toAffine.Point) (redV : V.toAffine.Point → U.toAffine.Point)
    (re : TracePointResidue i r E U red) (rv : TracePointResidue i r V U redV) :
    ∀ᶠ t in cofinite, ∀ x, red x = t → redV (q x) = β (red x) := by
  filter_upwards [trace_cofinite_specialize red h,hβ] with t ht hb
  intro x hx
  subst t
  obtain ⟨S,si,sr⟩ := trace_residue_coords i r E U red re x hb.1
  have hg := ht x rfl
  obtain ⟨hn,he⟩ := trace_residue_fractions i r rv S P Q
    (fun b => by rw [sr]; exact (hb.2.2 b).1) _ hg.2.1
    (fun b => by rw [si]; exact (hg.2.2 b).2)
  apply affineCoords_inj U.toAffine hn hb.2.1
  funext b
  rw [he b,sr,(hb.2.2 b).2]

end Q484.Crystal


