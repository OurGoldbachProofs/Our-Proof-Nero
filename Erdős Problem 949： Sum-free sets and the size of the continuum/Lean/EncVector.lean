import Mathlib
import Finite949
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {ι : Type} (idx : ι → M) (rat : ℚ → M)

def Graph (x : ι → ℚ) : Set M :=
  {p | ∃ i, x i ≠ 0 ∧ p = opairM (idx i) (rat (x i))}

theorem finite_graph {x : ι → ℚ} (hx : {i | x i ≠ 0}.Finite) :
    (Graph idx rat x).Finite := by
  apply (hx.image (fun i => opairM (idx i) (rat (x i)))).subset
  rintro p ⟨i,hi,rfl⟩
  exact ⟨i,hi,rfl⟩

theorem graph_unique {v w : M} {x : ι → ℚ}
    (hv : members v = Graph idx rat x) (hw : members w = Graph idx rat x) : v = w :=
  extM fun p => Set.ext_iff.mp (hv.trans hw.symm) p

theorem graph_exists {x : ι → ℚ} (hx : {i | x i ≠ 0}.Finite) :
    ∃! v : M, members v = Graph idx rat x := by
  obtain ⟨v,_,hv⟩ := finite_realize (finite_graph idx rat hx)
  exact ⟨v,hv,fun _ hw => graph_unique idx rat hw hv⟩

noncomputable def encode (x : ι →₀ ℚ) : M :=
  (graph_exists idx rat (x := x) (x.support.finite_toSet.subset (fun _ hi => Finsupp.mem_support_iff.mpr hi))).choose

theorem members_encode (x : ι →₀ ℚ) : members (encode idx rat x) = Graph idx rat x :=
  (graph_exists idx rat (x := x) (x.support.finite_toSet.subset (fun _ hi => Finsupp.mem_support_iff.mpr hi))).choose_spec.1

variable {idx rat}
theorem graph_mem_iff (hs : Function.Injective idx) (hr : Function.Injective rat)
    {i : ι} {r : ℚ} {x : ι → ℚ} :
    opairM (idx i) (rat r) ∈ Graph idx rat x ↔ x i ≠ 0 ∧ r = x i := by
  constructor
  · rintro ⟨j,hj,he⟩
    have h := opairM_inj he
    have hij := hs h.1
    subst j
    exact ⟨hj,hr h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨i,h,rfl⟩

theorem graph_injective (hs : Function.Injective idx) (hr : Function.Injective rat) :
    Function.Injective (Graph idx rat) := by
  intro x y eq
  funext i
  by_cases hx : x i = 0
  · by_contra he
    have hy : y i ≠ 0 := fun h => he (hx.trans h.symm)
    have mem := (graph_mem_iff hs hr (x := y) (i := i)).mpr ⟨hy,rfl⟩
    rw [← eq] at mem
    exact ((graph_mem_iff hs hr).mp mem).1 hx
  · have mem := (graph_mem_iff hs hr (x := x) (i := i)).mpr ⟨hx,rfl⟩
    rw [eq] at mem
    exact ((graph_mem_iff hs hr).mp mem).2

theorem encode_injective (hs : Function.Injective idx) (hr : Function.Injective rat) :
    Function.Injective (encode idx rat) := by
  intro x y eq
  have h := congrArg (members (M := M)) eq
  rw [members_encode,members_encode] at h
  exact DFunLike.coe_injective (graph_injective hs hr h)

def VectorM (K Q z v : M) : Prop :=
  IsFiniteM v ∧ v ⊆ₘ (K ×ₘ Q) ∧
  ∀ a b : M, opairM a b ∈ₘ v → b ≠ z ∧ ∀ c : M, opairM a c ∈ₘ v → b = c

#print axioms encode_injective
end E949.Enc
