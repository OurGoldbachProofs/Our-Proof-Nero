import Q484.Spread.Chart
import Q484.Spread.Transfer

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Spread
open Q484.Geometry
noncomputable section

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {ρ : Type} [Fintype ρ]

abbrev CompatibleScalars (S T L : Type) [Field S] [Field T] [Field L]
    [Algebra S T] [Algebra T L] [Algebra S L] := IsScalarTower S T L

theorem pullChart_factor {E : Type} [Field E] [Algebra F E] [Algebra E K]
    {X : Over (Spec (.of F))} {Z : Over (Spec (.of E))} {Y : Over (Spec (.of K))}
    {a : fieldSource F ⟶ X} {b : fieldSource E ⟶ Z} {c : fieldSource K ⟶ Y}
    (C : RegularChart X a ρ) (f : Z.left ⟶ X.left) (g : Y.left ⟶ Z.left)
    (h : Y.left ⟶ X.left)
    (hf : b.left ≫ f = fieldSpecMap F E ≫ a.left)
    (hg : c.left ≫ g = fieldSpecMap E K ≫ b.left)
    (hh : c.left ≫ h = fieldSpecMap F K ≫ a.left)
    (eq : g ≫ f = h) :
    pullChart C h hh = pullChart (pullChart C f hf) g hg := by
  subst h
  rfl

variable {A : AbelianVariety F} {B : AbelianVariety K}
  {U : VectorExtension A} {V : VectorExtension B}
  (P : Model U.total V.total) (hp : P.respectsAdd)

include hp in
theorem origin_proj :
    V.origin.left ≫ P.proj = fieldSpecMap F K ≫ U.origin.left := by
  have h := P.extend_proj hp 0
  rw [map_zero] at h
  exact h

def vectorChart (C : U.parameters ρ) : V.parameters ρ :=
  pullChart C P.proj (origin_proj P hp)

variable (E : IntermediateField F K) {D : AbelianVariety E} {W : VectorExtension D}
  (Q : Model U.total W.total) (hq : Q.respectsAdd)
  {L : Type} [NontriviallyNormedField L] [CharZero L] [Algebra K L]
  [Algebra E L] [tower : CompatibleScalars E K L]

include tower in
theorem normalized_transfer (C : U.parameters ρ) {p : ℕ}
    {log : V.points →+ (ρ → L)} (hl : V.normalizedLog p (vectorChart P hp C) log) :
    W.normalizedLog p (vectorChart Q hq C) (log.comp (P.transfer hp E Q hq)) := by
  obtain ⟨R, hR⟩ := P.factor E Q
  have h₀ := P.transfer_proj hp E Q hq R hR 0
  rw [map_zero] at h₀
  unfold vectorChart at hl
  rw [pullChart_factor C Q.proj R.proj P.proj (origin_proj Q hq) h₀
    (origin_proj P hp) hR] at hl
  exact vectorNormalizedLog_pull (F := E) (K := K) (L := L) (scalars := tower) (vectorChart Q hq C) R.proj h₀ (P.transfer hp E Q hq)
    (P.transfer_proj hp E Q hq R hR) hl

end
end Q484.Spread





