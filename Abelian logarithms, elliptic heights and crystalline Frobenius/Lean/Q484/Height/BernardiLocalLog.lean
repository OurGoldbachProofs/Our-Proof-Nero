import Q484.Height.BernardiCompact
import Q484.Signed.CommonMultiple

namespace Q484.Height
open Filter Topology

theorem bernardi_local_log {G E K : Type*} [AddCommGroup G] [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [CompactSpace E]
    [NormedField K] [CharZero K] (f : G →+ E) (U : AddSubgroup E)
    (hu : IsOpen (U : Set E)) (l : E → K) (hl : Tendsto l (𝓝 0) (𝓝 0))
    (ha : ∀ x ∈ U, ∀ y ∈ U, l (x+y) = l x + l y) :
    ∃! z : G →+ K, Tendsto z (comap f (𝓝 0)) (𝓝 0) ∧ ∀ A, f A ∈ U → z A = l (f A) := by
  let H := U.comap f
  letI : H.FiniteIndex := bernardi_comap_finiteIndex f U hu
  obtain ⟨m,hm,h⟩ := Q484.Signed.common_local_multiple (A := fun _ : Unit => G)
    (fun _ => H)
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have mem (A : G) : f (m • A) ∈ U := h () A
  have hz : l 0 = 0 := by
    have e := ha 0 U.zero_mem 0 U.zero_mem
    simpa using e.symm
  let z : G →+ K :=
    { toFun := fun A => l (f (m • A)) / (m : K)
      map_zero' := by simp [hz]
      map_add' := by
        intro A B
        rw [smul_add,map_add,ha _ (mem A) _ (mem B),add_div] }
  have eq (A : G) (hA : f A ∈ U) : z A = l (f A) := by
    have he (n : ℕ) : l (n • f A) = (n : K)*l (f A) := by
      induction n with
      | zero => simp [hz]
      | succ n ih =>
        rw [succ_nsmul,ha _ (U.nsmul_mem hA n) _ hA,ih,Nat.cast_succ,add_mul,one_mul]
    change l (f (m • A)) / (m : K) = _
    rw [map_nsmul,he,mul_div_cancel_left₀ _ hm']
  refine ⟨z,⟨?_,eq⟩,?_⟩
  · have ht : Tendsto f (comap f (𝓝 0)) (𝓝 0) := tendsto_comap
    apply (hl.comp ht).congr'
    filter_upwards [ht (hu.mem_nhds U.zero_mem)] with A hA
    exact (eq A hA).symm
  · intro g hg
    ext A
    apply mul_left_cancel₀ hm'
    rw [← nsmul_eq_mul,← nsmul_eq_mul,← map_nsmul,← map_nsmul,hg.2 _ (mem A),eq _ (mem A)]

end Q484.Height
