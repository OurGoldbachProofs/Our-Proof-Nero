import EncBranchRank
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

variable (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
theorem copyTableM_iff (bot : ord ⊥ = emptyM M) (lt : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    {φ ψ : X.coord → Y.coord} (hl : Function.Injective φ) (hr : Function.Injective ψ)
    (el : ∀ i, (l ⬝ₘ A.lab i) = B.lab (φ i))
    (er : ∀ i, (r ⬝ₘ A.lab i) = B.lab (ψ i))
    (strong : Prop) {d : M} (D : Finset Y.coord)
    (rep : ∀ x : M, x ∈ₘ d ↔ ∃ i ∈ D, B.lab i = x) :
    CopyTableM a b l r strong d ↔ CopyTable Set.univ φ ψ Y.ht Y.pair Y.closure strong
      (rank Y.ht Y.pair D) := by
  have low (i : Y.coord) :
      LowAt (ord (Y.ht i)) d (fHt b) (fPair b) ↔ rank Y.ht Y.pair D < Y.ht i := by
    simpa only [Finset.image_id] using lowAt_rank B.lab B.inj id Function.injective_id bot lt D rep
      _ _ Y.ht Y.pair B.height B.pair (Y.ht i)
  have inj : Function.Injective ord := by
    intro i j h
    apply le_antisymm
    · exact le_of_not_gt (fun t => mem_irreflM _ (h ▸ (lt j i).mpr t : ord j ∈ₘ ord j))
    · exact le_of_not_gt (fun t => mem_irreflM _ (h ▸ (lt i j).mpr t : ord j ∈ₘ ord j))
  simp only [CopyTableM,A.ball_lab,el,er,A.inj.eq_iff,B.inj.eq_iff,
    B.closure,B.height,B.pair,low,lt,inj.eq_iff,not_lt]
  constructor
  · rintro ⟨ov,avoid,cross,same,small⟩
    exact ⟨hl.injOn,hr.injOn,fun i _ j _ => ov i j,
      fun i hi j hj ne k hk => avoid i hi.2 j hj.2 ne k hk.2,
      fun i hi j hj k _ => cross i hi.2 j hj.2 k,
      fun s i _ => same s i,fun s i _ => small s i⟩
  · intro T
    exact ⟨fun i j => T.overlap i trivial j trivial,
      fun i hi j hj ne k hk => T.avoid i ⟨trivial,hi⟩ j ⟨trivial,hj⟩ ne k ⟨trivial,hk⟩,
      fun i hi j hj k => T.cross i ⟨trivial,hi⟩ j ⟨trivial,hj⟩ k trivial,
      fun s i => T.same s i trivial,fun s i => T.low s i trivial⟩
#print axioms copyTableM_iff
end E949.Enc
