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
theorem branchM_iff (bot : ord ⊥ = emptyM M) (lt : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    {φ : X.coord → Y.coord} (inj : Function.Injective φ)
    (ev : ∀ i, (f ⬝ₘ A.lab i) = B.lab (φ i)) :
    BranchM a b f ↔ Branch X Y Set.univ φ := by
  have cmp (j : X.coord) (D : Finset X.coord) (d : M)
      (rep : ∀ x : M, x ∈ₘ d ↔ ∃ i ∈ D, A.lab i = x) :
      (LowAt (fHt a (A.lab j)) d (fHt a) (fPair a) ↔
       LowAt (fHt b (f ⬝ₘ A.lab j)) d (fun i => fHt b (f ⬝ₘ i))
         (fun i k => fPair b (f ⬝ₘ i) (f ⬝ₘ k))) ↔
      (rank X.ht X.pair D < X.ht j ↔ rank Y.ht Y.pair (D.image φ) < Y.ht (φ j)) := by
    rw [A.height,ev,B.height,
      lowAt_rank A.lab A.inj id Function.injective_id bot lt D rep _ _ X.ht X.pair A.height A.pair,
      Finset.image_id, lowAt_rank A.lab A.inj φ inj bot lt D rep _ _ Y.ht Y.pair
        (fun i => by rw [ev,B.height]) (fun i k => by rw [ev,ev,B.pair])]
  unfold BranchM
  simp only [A.ball_lab]
  constructor
  · rintro ⟨le,low,cl⟩
    constructor
    · intro i _ j _
      have h := le i j
      simpa only [ev,A.height,B.height,lt,not_lt] using not_congr h
    · intro j _ D _
      obtain ⟨d,_,hd⟩ := finite_realize (D.finite_toSet.image A.lab)
      have rep : ∀ x : M, x ∈ₘ d ↔ ∃ i ∈ D, A.lab i = x := Set.ext_iff.mp hd
      apply (cmp j D d rep).mp
      apply low j
      intro x hx
      obtain ⟨i,_,rfl⟩ := (rep x).mp hx
      exact (A.coord _).mpr ⟨i,rfl⟩
    · intro i _ j _ ne k _
      simpa only [ev,A.closure,B.closure] using cl i j (A.inj.ne ne) k
  · intro br
    refine ⟨?_,?_,?_⟩
    · intro i j
      simp only [ev,A.height,B.height,lt,← not_le]
      exact not_congr (br.order i trivial j trivial)
    · intro j d sub
      let D := Finset.univ.filter (fun i => A.lab i ∈ₘ d)
      have rep : ∀ x : M, x ∈ₘ d ↔ ∃ i ∈ D, A.lab i = x := by
        intro x
        simp only [D,Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro hx
          obtain ⟨i,rfl⟩ := (A.coord _).mp (sub x hx)
          exact ⟨i,hx,rfl⟩
        · rintro ⟨i,hi,rfl⟩; exact hi
      exact (cmp j D d rep).mpr (br.comparison j trivial D (fun _ _ => trivial))
    · intro i j ne k
      simp only [ev,A.closure,B.closure]
      exact br.closure i trivial j trivial (fun e => ne (congrArg A.lab e)) k trivial
#print axioms branchM_iff
end E949.Enc
