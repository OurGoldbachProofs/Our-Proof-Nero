import Q473Plus.Exact.WordPowers
namespace Q473Plus.Exact
open Finset
variable {A : Type*} [NormedRing A]
def pieces (n k : ℕ) := (univ : Finset (Composition n)).filter (fun c => c.length = k)

def cuts (n : ℕ) := (antidiagonal n).filter fun ij => 0 < ij.2

theorem pieces_step (f : ℕ → A) (k n : ℕ) :
    (∑ c ∈ pieces n (k+1), (c.blocks.map f).prod) =
      ∑ ij ∈ cuts n, (∑ c ∈ pieces ij.1 k, (c.blocks.map f).prod) * f ij.2 := by
  classical
  simp only [Finset.sum_mul]
  rw [← Finset.sum_sigma (s := cuts n) (t := fun ij => pieces ij.1 k) (f := fun t : Σ ij : ℕ × ℕ, Composition ij.1 => (t.2.blocks.map f).prod * f t.1.2)]
  symm
  let append : (Σ ij : ℕ × ℕ, Composition ij.1) → List ℕ :=
    fun t => t.2.blocks ++ [t.1.2]
  let s := (cuts n).sigma fun ij => pieces ij.1 k
  have e (t) (h : t ∈ s) : t.1.1 + t.1.2 = n :=
    HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp (mem_sigma.mp h).1).1
  have pos (t) (h : t ∈ s) : 0 < t.1.2 := (mem_filter.mp (mem_sigma.mp h).1).2
  let F := fun t (h : t ∈ s) =>
    (t.2.append (Composition.single t.1.2 (pos t h))).cast (e t h)
  have blocks (t) (h : t ∈ s) : (F t h).blocks = append t := rfl
  apply Finset.sum_bij F
  · intro t ht
    have len := (mem_filter.mp (mem_sigma.mp ht).2).2
    apply mem_filter.mpr
    exact ⟨mem_univ _,by simp [Composition.length,blocks,append,← len,Composition.length]⟩
  · rintro ⟨⟨i,j⟩,u⟩ hu ⟨⟨i',j'⟩,v⟩ hv eq
    have he := congrArg Composition.blocks eq
    change u.blocks ++ [j] = v.blocks ++ [j'] at he
    have last := congrArg List.reverse he
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append,
      List.cons.injEq,List.reverse_inj] at last
    have ii : i = i' := u.blocks_sum.symm.trans ((congrArg List.sum last.2).trans v.blocks_sum)
    subst i'
    obtain ⟨rfl,heq⟩ := last
    rw [show u = v from Composition.ext heq]
  · intro c hc
    have len := (mem_filter.mp hc).2
    clear hc
    induction c using Composition.recOnAppendSingle with
    | zero => simp at len
    | append_single j i c ih =>
      refine ⟨⟨(i,j+1),c⟩,?_,rfl⟩
      apply mem_sigma.mpr
      exact ⟨mem_filter.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr rfl,Nat.succ_pos _⟩,
        mem_filter.mpr ⟨mem_univ _,by simpa [Composition.length,Composition.append,Composition.single] using len⟩⟩
  · intro t ht
    simp [blocks,append]
end Q473Plus.Exact
