import EncFrame
import HistorySupport
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction E949.Restriction.Padding
open scoped FirstOrder
namespace E949.Enc

theorem exists_send {ι κ : Type} {φ : ι → κ} (h : Function.Injective φ) :
    ∃ send, Relabels φ send := by
  classical
  refine ⟨fun x j => if hj : ∃ i, φ i = j then x hj.choose else 0,?_,?_⟩
  · intro x i
    have hi : ∃ k, φ k = φ i := ⟨i,rfl⟩
    dsimp only
    split
    · rename_i hchoice
      exact congrArg x (h hchoice.choose_spec)
    · exact False.elim (by contradiction)
  · intro x j hj
    dsimp only
    split
    · rename_i hchoice
      exact (hj hchoice).elim
    · rfl

theorem inj_of_relabels {ι κ : Type} {φ : ι → κ} {send : (ι → ℚ) → (κ → ℚ)}
    (h : Relabels φ send) : Function.Injective φ := by
  classical
  intro i j eq
  let x : ι → ℚ := fun k => if i = k then 1 else 0
  have hx : x i = x j := by rw [← h.1 x i,eq,h.1]
  by_contra ne
  simp [x,ne] at hx

variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} {ord : α → M} {rat : ℚ → M} {a b : M} {X Y : Frame α}

theorem coord_ran_iff (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
    {l : M} (hl : IsInjM l (fCoord a) (fCoord b))
    {φ : X.coord → Y.coord} (hφ : ∀ i, (l ⬝ₘ A.lab i) = B.lab (φ i)) (v : M) :
    v ∈ₘ ranM l ↔ ∃ i, B.lab (φ i) = v := by
  rw [mem_ranM]
  constructor
  · rintro ⟨u,hu⟩
    have h := (opairM_mem_prodM.mp (hl.1.1 _ hu)).1
    obtain ⟨i,rfl⟩ := (A.coord _).mp h
    exact ⟨i, (hφ i).symm.trans (appM_eq_of_mem hl.1 hu)⟩
  · rintro ⟨i,rfl⟩
    exact ⟨A.lab i,by rw [← hφ]; exact opairM_appM_mem hl.1 ((A.coord _).mpr ⟨i,rfl⟩)⟩

theorem coord_union_iff (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
    {l r : M} (hl : IsInjM l (fCoord a) (fCoord b)) (hr : IsInjM r (fCoord a) (fCoord b))
    {φ ψ : X.coord → Y.coord} (hφ : ∀ i, (l ⬝ₘ A.lab i) = B.lab (φ i))
    (hψ : ∀ i, (r ⬝ₘ A.lab i) = B.lab (ψ i)) :
    fCoord b = (ranM l ∪ₘ ranM r) ↔ (Set.univ : Set Y.coord) = (φ '' Set.univ) ∪ (ψ '' Set.univ) := by
  have eq : ∀ v, v ∈ₘ (ranM l ∪ₘ ranM r) ↔ (∃ i, B.lab (φ i) = v) ∨ (∃ i, B.lab (ψ i) = v) :=
    fun v => by rw [mem_unionM,coord_ran_iff A B hl hφ,coord_ran_iff A B hr hψ]
  constructor
  · intro h
    apply Set.eq_of_subset_of_subset _ (Set.subset_univ _)
    intro j _
    have hj := (B.coord (B.lab j)).mpr ⟨j,rfl⟩
    rw [h,eq] at hj
    rcases hj with ⟨i,e⟩ | ⟨i,e⟩
    · exact Or.inl ⟨i,Set.mem_univ _,B.inj e⟩
    · exact Or.inr ⟨i,Set.mem_univ _,B.inj e⟩
  · intro h
    apply extM
    intro v
    rw [B.coord,eq]
    constructor
    · rintro ⟨j,rfl⟩
      have hj : j ∈ (φ '' Set.univ) ∪ (ψ '' Set.univ) := h ▸ Set.mem_univ j
      rcases hj with ⟨i,_,rfl⟩|⟨i,_,rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,e⟩|⟨i,e⟩) <;> exact ⟨_,e⟩

#print axioms exists_send
#print axioms inj_of_relabels
#print axioms coord_union_iff
end E949.Enc
