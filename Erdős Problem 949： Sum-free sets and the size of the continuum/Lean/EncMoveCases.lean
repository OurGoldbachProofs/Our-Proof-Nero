import EncMoveBridge
import EncDangerAbs
import EncBranchAbs
import EncBranchTable
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc
noncomputable section
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

open E949.History E949.Ranked
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b l r : M} {X Y : Frame α}

set_option maxHeartbeats 1800000 in
theorem move_cases (wf : WellFounded (L_ZFC.Mem (M := M)))
    (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
    (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j) (bot : ord ⊥ = emptyM M)
    (ri : Function.Injective rat)
    (P : Iso.Presentation M (X.coord → ℚ)) (Q : Iso.Presentation M (Y.coord → ℚ))
    (xp : ∀ x, members (P.e x) = Graph A.lab rat x)
    (yp : ∀ y, members (Q.e y) = Graph B.lab rat y)
    (ad : P.add = Q.add)
    {φ ψ : X.coord → Y.coord} (il : Function.Injective φ) (ir : Function.Injective ψ)
    (el : ∀ i, (l ⬝ₘ A.lab i) = B.lab (φ i)) (er : ∀ i, (r ⬝ₘ A.lab i) = B.lab (ψ i))
    {L R : (X.coord → ℚ) → Y.coord → ℚ} (hl : Relabels φ L) (hr : Relabels ψ R) :
    ((CopyTableM a b l r False (emptyM M) ∧ fSpec b = oldUnion a l r) ∨
     ∃ p j U w : M, DangerM P.U P.add P.definable a p j U ∧ ¬ (l ⬝ₘ j) = (r ⬝ₘ j) ∧
       CopyTableM a b l r True (moveActiveM (moveSpec l U)) ∧
       w ∈ₘ Q.U ∧ P.add (stepSum P.add l r p) w = emptyM M ∧
       fSpec b = (oldUnion a l r ∪ₘ pairM (stepSum P.add l r p) w)) ↔
    ((CopyTable Set.univ φ ψ Y.ht Y.pair Y.closure False ⊥ ∧
      Y.spectrum = (L '' X.spectrum) ∪ (R '' X.spectrum)) ∨
     ∃ p j U, Danger X p j U ∧ j ∈ petal Set.univ φ ψ ∧
       CopyTable Set.univ φ ψ Y.ht Y.pair Y.closure True
         (rank Y.ht Y.pair (active (L '' U))) ∧
       Y.spectrum = ((L '' X.spectrum) ∪ (R '' X.spectrum)) ∪
         {L p + R p, -(L p + R p)}) := by
  have hs : CodedSpec A.lab rat (fSpec a) X.spectrum := A.spec
  have ht : CodedSpec B.lab rat (fSpec b) Y.spectrum := B.spec
  have old : CodedSpec B.lab rat (oldUnion a l r) ((L '' X.spectrum) ∪ (R '' X.spectrum)) :=
    (hs.moved hl el).union (hs.moved hr er)
  have check : ∀ {S T}, CodedSpec B.lab rat S T → (fSpec b = S ↔ Y.spectrum = T) := by
    rintro S T h
    constructor
    · rintro rfl
      exact ht.ext_set h B.inj ri
    · intro e
      rw [← e] at h
      exact ht.unique h
  have weak := copyTableM_iff A B bot lo il ir el er False (d := emptyM M) ∅
    (fun x => by simp [notMem_emptyM])
  have zero : rank Y.ht Y.pair ∅ = ⊥ := by simp [rank]
  rw [zero] at weak
  rw [weak,check old]
  apply or_congr Iff.rfl
  have sum (x : X.coord → ℚ) : stepSum P.add l r (P.e x) = Q.e (L x + R x) := by
    rw [stepSum,ad,graph_unique B.lab rat (moveVector_graph hl el (xp x)) (yp _),
      graph_unique B.lab rat (moveVector_graph hr er (xp x)) (yp _),Q.law]
  constructor
  · rintro ⟨p,j,U,w,d,ne,tab,hw,neg,spec⟩
    obtain ⟨x,i,D,rfl,rfl,hu,dg⟩ := dangerM_decode wf A lo bot P xp ri d
    obtain ⟨z,rfl⟩ := (Q.rep _).mp hw
    rw [sum,ad,Q.law,← graph_zero Q yp] at neg
    have ez : z = -(L x + R x) := eq_neg_of_add_eq_zero_right (Q.inj neg)
    subst z
    rw [sum] at spec
    rw [el,er] at ne
    refine ⟨x,i,D,dg,⟨trivial,fun h => ne (congrArg B.lab h)⟩,?_,?_⟩
    · exact (copyTableM_iff A B bot lo il ir el er True _
        (((coded_image P xp hu).moved hl el).active)).mp tab
    · exact (check (old.union (coded_pair (yp _) (yp _)))).mp spec
  · rintro ⟨x,i,D,d,ne,tab,spec⟩
    obtain ⟨U,hu,dg⟩ := dangerM_encode wf A lo bot P xp ri d
    refine ⟨P.e x,A.lab i,U,Q.e (-(L x + R x)),dg,?_,?_,Q.mem _,?_,?_⟩
    · rw [el,er]; exact fun h => ne.2 (B.inj h)
    · exact (copyTableM_iff A B bot lo il ir el er True _
        (((coded_image P xp hu).moved hl el).active)).mpr tab
    · rw [sum,ad,Q.law,add_neg_cancel,graph_zero Q yp]
    · rw [sum]
      exact (check (old.union (coded_pair (yp _) (yp _)))).mpr spec

#print axioms move_cases
end
end E949.Enc
