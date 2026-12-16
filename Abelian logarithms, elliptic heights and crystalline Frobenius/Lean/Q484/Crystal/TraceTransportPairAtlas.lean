import Q484.Crystal.TraceTransportPathAtlas
import Q484.Crystal.TraceTransportTruncEval

namespace Q484.Crystal
noncomputable section
open Polynomial
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {I : Ideal A} {N : ℕ} {J : Type*}

theorem trace_trunc_eval_zero_of_mem (N : ℕ) (pos : 0 < N)
    (z : AdjoinRoot (X^N : A[X])) (hz : z ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])}) :
    traceTruncEval N (0 : A) (zero_pow pos.ne') z = 0 := by
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hz
  rw [map_mul,trace_trunc_eval_root,zero_mul]

local notation "T" => AdjoinRoot (X^N : A[X])
local notation "ι" => algebraMap A T

set_option maxHeartbeats 900000 in
def tracePairAtlasWithEval (pos : 0 < N) (x y a b : J → A)
    (hx : ∀ i j, x i-x j ∈ I) (hy : ∀ i j, y i-y j ∈ I)
    (p : J → T × T) (hp : ∀ i, (p i).1 ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])} ∧
      (p i).2 ∈ Ideal.span {AdjoinRoot.root (X^N : A[X])})
    (f : J → B →ₐ[R] A) (path : J → B →ₐ[R] T)
    (atZero : ∀ i z, traceTruncEval N (0 : A) (zero_pow pos.ne') (path i z) = f i z)
    (rebase : ∀ i j,
      let t := ι (b j)*(ι (x i)+(p i).1-ι (x j))-ι (a j)*(ι (y i)+(p i).2-ι (y j))
      ∃ ht : t^N = 0, ι (x j)+traceTruncSubst N t ht (p j).1 = ι (x i)+(p i).1 ∧
        ι (y j)+traceTruncSubst N t ht (p j).2 = ι (y i)+(p i).2)
    (ext : ∀ i j (σ : T →ₐ[A] T),
      ι (x j)+σ (p j).1 = ι (x i)+(p i).1 →
      ι (y j)+σ (p j).2 = ι (y i)+(p i).2 →
      (σ.restrictScalars R).comp (path j) = path i) :
    {P : TracePathAtlas R A B I N J // P.f = f ∧ P.path = path ∧
      ∀ i j, P.ev i j (AdjoinRoot.root _) = b i*(x j-x i)-a i*(y j-y i)} := by
  let t := fun i j => ι (b j)*(ι (x i)+(p i).1-ι (x j))-ι (a j)*(ι (y i)+(p i).2-ι (y j))
  let shift := fun i j => traceTruncSubst N (t i j) (rebase i j).choose
  let e := traceTruncEval N (0 : A) (zero_pow pos.ne')
  have root (i j) : shift i j (AdjoinRoot.root (X^N : A[X])) = t i j :=
    trace_trunc_subst_root N _ _
  have zero (i j) : e (t i j) = b j*(x i-x j)-a j*(y i-y j) := by
    simp only [e,t,map_sub,map_mul,map_add,AlgHom.commutes,Algebra.algebraMap_self_apply,
      trace_trunc_eval_zero_of_mem N pos _ (hp i).1,trace_trunc_eval_zero_of_mem N pos _ (hp i).2,
      add_zero]
  have change (i j) : ((shift i j).restrictScalars R).comp (path j) = path i :=
    ext i j _ (rebase i j).choose_spec.1 (rebase i j).choose_spec.2
  refine ⟨{ f := f, path := path, ev := fun i j => e.comp (shift j i), shift := shift, change := change, mem := ?_, zero := ?_, target := ?_, coord := ?_ },rfl,rfl,fun i j =>
      (congrArg e (root j i)).trans (zero j i)⟩
  · intro i j
    rw [AlgHom.comp_apply,root,zero]
    exact I.sub_mem (I.mul_mem_left _ (hx j i)) (I.mul_mem_left _ (hy j i))
  · intro i
    rw [AlgHom.comp_apply,root,zero,sub_self,sub_self,mul_zero,mul_zero,sub_self]
  · intro i j z
    have h : shift j i (path i z) = path j z := DFunLike.congr_fun (change j i) z
    rw [AlgHom.comp_apply,h]
    exact atZero j z
  · intro i j k
    have ex : ι (x i)+shift k i (p i).1 = ι (x k)+(p k).1 := (rebase k i).choose_spec.1
    have ey : ι (y i)+shift k i (p i).2 = ι (y k)+(p k).2 := (rebase k i).choose_spec.2
    have comp : shift k i (t i j) = t k j := by
      simp only [t,map_sub,map_mul,map_add,AlgHom.commutes,ex,ey]
    rw [AlgHom.comp_apply,AlgHom.comp_apply,root,root,comp]

end
end Q484.Crystal


