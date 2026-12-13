import EncFrame
import EncDef
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Restriction E949.Ranked
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M}
variable {a b f l r : M} {X Y : Frame α}

variable (A : FrameRep ord rat a X) (B : FrameRep ord rat b Y)
theorem FrameRep.ball_lab (P : M → Prop) :
    (∀ i : M, i ∈ₘ fCoord a → P i) ↔ ∀ i, P (A.lab i) := by
  simp only [A.coord]
  exact ⟨fun h i => h _ ⟨i,rfl⟩,by rintro h _ ⟨i,rfl⟩; exact h i⟩

theorem decode_inj (hf : IsInjM f (fCoord a) (fCoord b)) :
    ∃! φ : X.coord → Y.coord, Function.Injective φ ∧ ∀ i, (f ⬝ₘ A.lab i) = B.lab (φ i) := by
  have mem : ∀ i, A.lab i ∈ₘ fCoord a := fun i => (A.coord _).mpr ⟨i,rfl⟩
  choose φ h using fun i => (B.coord _).mp (appM_mem hf.1 (mem i))
  refine ⟨φ,⟨?_,fun i => (h i).symm⟩,?_⟩
  · intro i j eq
    apply A.inj
    apply hf.2 _ (mem i) _ (mem j)
    rw [← h,← h,eq]
  · intro ψ hψ
    exact funext fun i => B.inj ((hψ.2 i).symm.trans (h i).symm)

theorem encode_inj (φ : X.coord → Y.coord) (hφ : Function.Injective φ) :
    ∃ f : M, IsInjM f (fCoord a) (fCoord b) ∧ ∀ i, (f ⬝ₘ A.lab i) = B.lab (φ i) := by
  obtain ⟨f,_,graph⟩ := finite_realize
    (Set.finite_range (fun i => opairM (A.lab i) (B.lab (φ i))))
  have mem : ∀ z, z ∈ₘ f ↔ ∃ i, opairM (A.lab i) (B.lab (φ i)) = z :=
    Set.ext_iff.mp graph
  have fn : IsFuncM f (fCoord a) (fCoord b) := by
    constructor
    · intro z hz
      obtain ⟨i,rfl⟩ := (mem _).mp hz
      exact opairM_mem_prodM.mpr ⟨(A.coord _).mpr ⟨i,rfl⟩,(B.coord _).mpr ⟨_,rfl⟩⟩
    · intro z hz
      obtain ⟨i,rfl⟩ := (A.coord _).mp hz
      refine ⟨_,(B.coord _).mpr ⟨φ i,rfl⟩,(mem _).mpr ⟨i,rfl⟩,?_⟩
      intro y hy
      obtain ⟨j,hj⟩ := (mem _).mp hy
      have hji := A.inj (opairM_inj hj).1
      subst j
      exact (opairM_inj hj).2.symm
  have ev : ∀ i, (f ⬝ₘ A.lab i) = B.lab (φ i) :=
    fun i => appM_eq_of_mem fn ((mem _).mpr ⟨i,rfl⟩)
  refine ⟨f,⟨fn,?_⟩,ev⟩
  intro x hx y hy eq
  obtain ⟨i,rfl⟩ := (A.coord _).mp hx
  obtain ⟨j,rfl⟩ := (A.coord _).mp hy
  rw [ev,ev] at eq
  exact congrArg A.lab (hφ (B.inj eq))
#print axioms encode_inj
end E949.Enc
