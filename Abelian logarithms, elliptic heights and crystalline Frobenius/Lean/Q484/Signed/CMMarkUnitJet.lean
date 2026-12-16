import Q484.Signed.CMMarkWeightedGeom
import Q484.Signed.CMMarkJetErrorPolynomial

namespace Q484.Signed
open Q484.HeightGrid MvPolynomial

variable {I J F K X : Type} [Field F] [NumberField F] [NormedField K]

def CMUnitJet (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K)
    (R : MarkParam I J → ℝ) (base N factor cut : ℕ) (rank : X → ℕ)
    (B δ : ℝ) (D M : Matrix X X K) : Prop :=
  CMMarkWeighted c φ R base N factor cut rank 0 0 1 1 1 B M ∧
    CMJetError rank 1 B δ D M

variable [CompleteSpace K] [IsUltrametricDist K]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut : ℕ} {rank : X → ℕ} {B δ : ℝ} {D M P Q : Matrix X X K}

theorem CMUnitJet.of_zero_one
    (hM : CMMarkWeighted c φ R base N factor cut rank 0 0 1 0 1 B M)
    (hErr : CMJetError rank 1 B δ D M) :
    CMUnitJet c φ R base N factor cut rank B δ D M := by
  refine ⟨⟨hM.zero, ?_⟩, hErr⟩
  intro i j hij
  exact (hM.entry i j hij).mono (by simp) le_rfl le_rfl

variable [Fintype X]

theorem CMUnitJet.mul (h : CMUnitJet c φ R base N factor cut rank B δ D M)
    (g : CMUnitJet c φ R base N factor cut rank B δ P Q)
    (hR : ∀ i, 0 ≤ R i) (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMUnitJet c φ R base N factor cut rank B δ (D*P) (M*Q) := by
  constructor
  · simpa only [zero_add, one_mul] using h.1.mul g.1 hR zero_le_one zero_le_one hB
  · simpa only [one_mul] using h.2.mul g.2 zero_le_one zero_le_one hB hδ

variable [DecidableEq X] [Nonempty (MarkParam I J)]

theorem CMUnitJet.one (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    CMUnitJet c φ R base N factor cut rank B δ (1 : Matrix X X K) 1 := by
  refine ⟨CMMarkWeighted.one hB, ?_⟩
  simpa only [one_smul] using cm_mark_jet_error_scalar (rank := rank)
    (1 : K) (show ‖(1:K)‖ ≤ 1 from norm_one.le) hB hδ

theorem CMUnitJet.word {V : Type} {D M : V → Matrix X X K}
    (h : ∀ x, CMUnitJet c φ R base N factor cut rank B δ (D x) (M x))
    (hR : ∀ i, 0 ≤ R i) (hB : 0 ≤ B) (hδ : 0 ≤ δ) (w : List V) :
    CMUnitJet c φ R base N factor cut rank B δ (w.map D).prod (w.map M).prod := by
  induction w with
  | nil => exact CMUnitJet.one hB hδ
  | cons x w ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x).mul ih hR hB hδ

end Q484.Signed
