import EncAdd
import EncVector
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder Classical
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC] {ι : Type}
    {idx : ι → M} {rat : ℚ → M} {K Q : M} {f : M → M → M}

theorem read_graph (hi : Function.Injective idx) {v : M} {x : ι → ℚ}
    (hv : members v = Graph idx rat x) (i : ι) :
    readAt (rat 0) v (idx i) = rat (x i) := by
  have entry : ∀ b : M, opairM (idx i) b ∈ₘ v ↔ x i ≠ 0 ∧ b = rat (x i) := by
    intro b
    rw [show opairM (idx i) b ∈ₘ v ↔ opairM (idx i) b ∈ Graph idx rat x from
      Set.ext_iff.mp hv _]
    constructor
    · rintro ⟨j,hj,h⟩
      obtain ⟨he,hh⟩ := opairM_inj h
      obtain rfl := hi he
      exact ⟨hj,hh⟩
    · rintro ⟨hn,rfl⟩
      exact ⟨i,hn,rfl⟩
  by_cases hx : x i = 0
  · have no : ¬ idx i ∈ₘ domM v := by
      rintro h
      obtain ⟨b,hb⟩ := mem_domM.mp h
      exact ((entry b).mp hb).1 hx
    rw [readAt, if_neg no, hx]
  · have yes := (entry (rat (x i))).mpr ⟨hx,rfl⟩
    have single : ∃ b : M, opairM (idx i) b ∈ₘ v ∧
        ∀ b' : M, opairM (idx i) b' ∈ₘ v → b' = b :=
      ⟨_,yes,fun b hb => ((entry b).mp hb).2⟩
    rw [readAt, if_pos (mem_domM.mpr ⟨_,yes⟩), appM, dif_pos single]
    exact ((entry _).mp (Classical.choose_spec single).1).2

theorem sparse_graph (hk : Set.range idx = members K)
    (hq : Set.range rat = members Q) (hr : Function.Injective rat)
    (hf : DefFn2 M f) {p : M} {x : ι → ℚ}
    (he : ∀ i, f p (idx i) = rat (x i)) :
    members (sparse K Q (rat 0) hf p) = Graph idx rat x := by
  apply Set.ext
  intro w
  rw [show w ∈ members (sparse K Q (rat 0) hf p) ↔ _ from mem_sparse K Q (rat 0) hf p w]
  constructor
  · rintro ⟨a,ha,_,hn,rfl⟩
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp hk _).mpr ha
    rw [he] at hn ⊢
    exact ⟨i,fun h => hn (congrArg rat h),rfl⟩
  · rintro ⟨i,hn,rfl⟩
    refine ⟨idx i,(Set.ext_iff.mp hk _).mp ⟨i,rfl⟩,?_⟩
    rw [he]
    exact ⟨(Set.ext_iff.mp hq _).mp ⟨_,rfl⟩,fun h => hn (hr h),rfl⟩

theorem vectorAdd_graph (hk : Set.range idx = members K)
    (hq : Set.range rat = members Q) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (hf : DefFn2 M f)
    (hadd : ∀ a b, f (rat a) (rat b) = rat (a+b))
    {v w : M} {x y : ι → ℚ}
    (hv : members v = Graph idx rat x) (hw : members w = Graph idx rat y) :
    members (vectorAdd K Q (rat 0) hf v w) = Graph idx rat (x+y) := by
  unfold vectorAdd
  apply sparse_graph hk hq hr
  intro i
  simp only [fstM_opairM,sndM_opairM,read_graph hi hv,read_graph hi hw,hadd,Pi.add_apply]

theorem vectorScale_graph (hk : Set.range idx = members K)
    (hq : Set.range rat = members Q) (hi : Function.Injective idx)
    (hr : Function.Injective rat) (hf : DefFn2 M f)
    (hmul : ∀ a b, f (rat a) (rat b) = rat (a*b))
    (a : ℚ) {v : M} {x : ι → ℚ} (hv : members v = Graph idx rat x) :
    members (vectorScale K Q (rat 0) hf (rat a) v) = Graph idx rat (a • x) := by
  unfold vectorScale
  apply sparse_graph hk hq hr
  intro i
  simp only [fstM_opairM,sndM_opairM,read_graph hi hv,hmul,Pi.smul_apply,smul_eq_mul]
#print axioms vectorAdd_graph
#print axioms vectorScale_graph
end E949.Enc
